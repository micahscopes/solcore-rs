//! Shared fork and proposal selection for EVM code generation.

use std::{fmt, str::FromStr};

use hir::{
    Db,
    diag::{Diagnostic, DiagnosticCode},
    span::Span,
};
pub use sonatina_triple::{
    EVM_PROPOSALS_TOML, EVM_PROPOSALS_TOML_SHA256, EvmVersion, ProposalCombo,
};
use sonatina_triple::{OperatingSystem, TargetTriple};

pub struct Opcode {
    name: &'static str,
    pub byte: u8,
    pub inputs: usize,
    pub outputs: usize,
    proposal: u16,
    enabling_target: &'static str,
}

const fn op(
    name: &'static str,
    byte: u8,
    inputs: usize,
    outputs: usize,
    proposal: u16,
    enabling_target: &'static str,
) -> Opcode {
    Opcode {
        name,
        byte,
        inputs,
        outputs,
        proposal,
        enabling_target,
    }
}

// Surface-builtin to proposal mapping. Target parsing, canonicalization,
// dependencies, and opcode-conflict rules live in `sonatina_triple::ProposalCombo`.
const PROPOSAL_OPCODES: &[Opcode] = &[
    op("approve", 0xaa, 3, 0, 8141, "bogota"),
    op("txparam", 0xb0, 1, 1, 8141, "bogota"),
    op("framedataload", 0xb1, 2, 1, 8141, "bogota"),
    op("framedatacopy", 0xb2, 4, 0, 8141, "bogota"),
    op("frameparam", 0xb3, 2, 1, 8141, "bogota"),
    op("hasclaim", 0xb4, 3, 1, 8141, "bogota"),
    op("setselfdelegate", 0xa7, 1, 0, 7851, "bogota"),
    op("txtrace", 0xb6, 2, 1, 7906, "bogota+7906"),
    op("eventdatacopy", 0xb7, 4, 0, 7906, "bogota+7906"),
    op("setcodefrom", 0xa7, 1, 1, 8298, "bogota-7851+8298"),
    // EIP-8565: opcode byte 0xa5 is marked tentative in the specification.
    op("vouch", 0xa5, 2, 0, 8565, "bogota@70b153fe"),
];

fn find_proposal_opcode(name: &str) -> Option<&'static Opcode> {
    PROPOSAL_OPCODES.iter().find(|opcode| opcode.name == name)
}

pub fn is_proposal_builtin(name: &str) -> bool {
    find_proposal_opcode(name).is_some()
}

/// An EVM fork and its resolved explicit proposal combination.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EvmTarget {
    fork: EvmVersion,
    operating_system: OperatingSystem,
}

impl From<EvmVersion> for EvmTarget {
    fn from(fork: EvmVersion) -> Self {
        Self {
            fork,
            operating_system: OperatingSystem::Evm(fork),
        }
    }
}

impl FromStr for EvmTarget {
    type Err = TargetError;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        let combo = ProposalCombo::parse(value).map_err(|error| {
            let message = error.to_string();
            let code = if message.contains("conflicting_opcodes") {
                DiagnosticCode::EVM_OPCODE_CONFLICT
            } else {
                DiagnosticCode::EVM_PROPOSAL_OPTION
            };
            TargetError { code, message }
        })?;
        let triple = TargetTriple::parse(&format!("evm-ethereum-{}", combo.canonical()))
            .map_err(|error| TargetError::option(error.to_string()))?;
        let operating_system = triple.operating_system;
        let fork = operating_system.evm_version().unwrap_or(EvmVersion::Bogota);
        Ok(Self {
            fork,
            operating_system,
        })
    }
}

impl fmt::Display for EvmTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.operating_system)
    }
}

impl EvmTarget {
    pub fn fork(self) -> EvmVersion {
        self.fork
    }

    pub fn combo(self) -> Option<ProposalCombo> {
        self.operating_system.proposal_combo()
    }

    pub fn canonical(self) -> String {
        self.operating_system.canonical_os_name()
    }

    pub fn has_variable_claims(self) -> bool {
        self.operating_system.has_variable_claims()
    }

    pub fn has_vouch(self) -> bool {
        self.operating_system.has_vouch()
    }

    pub fn has_txparam_sig_hash(self) -> bool {
        self.operating_system.has_txparam_sig_hash()
    }

    pub fn operating_system(self) -> OperatingSystem {
        self.operating_system
    }

    /// Rejects `TXPARAM(0x08)` (`TXPARAM_SIG_HASH`) on targets that removed it.
    pub fn check_txparam_selector(self, selector: u64) -> Result<(), TargetError> {
        if selector == 0x08
            && self.combo().is_some_and(|combo| combo.has(8141))
            && !self.has_txparam_sig_hash()
        {
            return Err(TargetError {
                code: DiagnosticCode::EVM_INSTRUCTION_PROPOSAL,
                message: format!(
                    "TXPARAM(0x08) (TXPARAM_SIG_HASH) was removed in `{}`; use HASCLAIM with a zero msg",
                    self.canonical()
                ),
            });
        }
        Ok(())
    }

    /// Checks a draft builtin's availability and returns its opcode metadata.
    pub fn proposal_opcode(self, name: &str) -> Result<Option<&'static Opcode>, TargetError> {
        let Some(opcode) = find_proposal_opcode(name) else {
            return Ok(None);
        };
        if self.fork < EvmVersion::Bogota {
            return Err(TargetError {
                code: DiagnosticCode::EVM_INSTRUCTION_FORK,
                message: format!("builtin `{name}` requires bogota or a later EVM version"),
            });
        }
        let enabled = self
            .combo()
            .is_some_and(|combo| combo.supports_proposal(opcode.proposal));
        if !enabled {
            return Err(TargetError {
                code: DiagnosticCode::EVM_INSTRUCTION_PROPOSAL,
                message: format!(
                    "builtin `{name}` requires EIP-{}; use --evm-version {}",
                    opcode.proposal, opcode.enabling_target
                ),
            });
        }
        Ok(Some(opcode))
    }
}

#[derive(Debug)]
pub struct TargetError {
    code: &'static str,
    message: String,
}

impl TargetError {
    fn option(message: String) -> Self {
        Self {
            code: DiagnosticCode::EVM_PROPOSAL_OPTION,
            message,
        }
    }

    pub fn code(&self) -> &'static str {
        self.code
    }

    pub fn message(&self) -> &str {
        &self.message
    }

    pub fn at<'db>(self, db: &'db dyn Db, span: Span<'db>) -> Diagnostic {
        Diagnostic::error(self.message)
            .with_code(self.code)
            .with_primary_label(db, span, None::<String>)
    }
}

impl fmt::Display for TargetError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "error[{}]: {}", self.code, self.message)
    }
}

impl std::error::Error for TargetError {}

#[cfg(test)]
mod tests {
    use super::*;

    const VENDORED_PROPOSALS_TOML: &str = include_str!("../data/evm-proposals.toml");
    const VENDORED_VECTORS_TOML: &str = include_str!("../data/evm-proposals-vectors.toml");
    const PINNED_SHA256: &str = "07181530b12b275e7620e695d70dbdfb693dd0620186c38cdd00fd17f9111279";

    // Minimal FIPS 180-4 SHA-256 helper so `solcore-hull` stays dependency-free.
    fn sha256_hex(data: &[u8]) -> String {
        const K: [u32; 64] = [
            0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
            0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
            0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
            0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
            0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
            0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
            0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
            0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
            0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
            0xc67178f2,
        ];
        let mut h: [u32; 8] = [
            0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
            0x5be0cd19,
        ];
        let bit_len = (data.len() as u64) * 8;
        let mut msg = data.to_vec();
        msg.push(0x80);
        while msg.len() % 64 != 56 {
            msg.push(0);
        }
        msg.extend_from_slice(&bit_len.to_be_bytes());
        for chunk in msg.chunks_exact(64) {
            let mut w = [0u32; 64];
            for (i, word) in chunk.chunks_exact(4).enumerate() {
                w[i] = u32::from_be_bytes(word.try_into().unwrap());
            }
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }
            let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
            for i in 0..64 {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let ch = (e & f) ^ ((!e) & g);
                let temp1 = hh
                    .wrapping_add(s1)
                    .wrapping_add(ch)
                    .wrapping_add(K[i])
                    .wrapping_add(w[i]);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let maj = (a & b) ^ (a & c) ^ (b & c);
                let temp2 = s0.wrapping_add(maj);
                hh = g;
                g = f;
                f = e;
                e = d.wrapping_add(temp1);
                d = c;
                c = b;
                b = a;
                a = temp1.wrapping_add(temp2);
            }
            for (dst, add) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
                *dst = dst.wrapping_add(add);
            }
        }
        let mut out = String::with_capacity(64);
        for word in h {
            for byte in word.to_be_bytes() {
                out.push_str(&format!("{byte:02x}"));
            }
        }
        out
    }

    fn parse_toml_sections(toml: &str, header: &str) -> Vec<Vec<(String, String)>> {
        let mut sections = Vec::new();
        let mut current: Option<Vec<(String, String)>> = None;
        let mut lines = toml.lines();
        while let Some(raw) = lines.next() {
            let line = raw.trim();
            if line == header {
                if let Some(sec) = current.take() {
                    sections.push(sec);
                }
                current = Some(Vec::new());
                continue;
            }
            if line.starts_with('[') && line.ends_with(']') {
                if let Some(sec) = current.take() {
                    sections.push(sec);
                }
                continue;
            }
            let Some(sec) = current.as_mut() else {
                continue;
            };
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let Some((key, val_start)) = line.split_once('=') else {
                continue;
            };
            let mut val = val_start.trim().to_owned();
            if val.starts_with('[') && !val.contains(']') {
                for next in lines.by_ref() {
                    let trimmed = next.trim();
                    val.push(' ');
                    val.push_str(trimmed);
                    if trimmed.contains(']') {
                        break;
                    }
                }
            }
            sec.push((key.trim().to_owned(), val));
        }
        if let Some(sec) = current.take() {
            sections.push(sec);
        }
        sections
    }

    fn unquote(val: &str) -> &str {
        val.strip_prefix('"')
            .and_then(|s| s.strip_suffix('"'))
            .unwrap_or_else(|| panic!("expected quoted string, got `{val}`"))
    }

    fn parse_u16_array(val: &str) -> Vec<u16> {
        let inner = val
            .strip_prefix('[')
            .and_then(|s| s.strip_suffix(']'))
            .unwrap_or_else(|| panic!("expected array, got `{val}`"))
            .trim();
        if inner.is_empty() {
            return Vec::new();
        }
        inner
            .split(',')
            .map(|item| item.trim().parse::<u16>().unwrap())
            .collect()
    }

    fn field<'a>(sec: &'a [(String, String)], name: &str) -> &'a str {
        sec.iter()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.as_str())
            .unwrap_or_else(|| panic!("missing field `{name}` in {sec:?}"))
    }

    #[test]
    fn vendored_proposals_toml_matches_sonatina_and_sha256() {
        assert_eq!(
            VENDORED_PROPOSALS_TOML.as_bytes(),
            EVM_PROPOSALS_TOML.as_bytes()
        );
        assert_eq!(EVM_PROPOSALS_TOML_SHA256, PINNED_SHA256);
        assert_eq!(
            sha256_hex(VENDORED_PROPOSALS_TOML.as_bytes()),
            PINNED_SHA256
        );
    }

    #[test]
    fn conformance_vectors_all_pass() {
        let vectors = parse_toml_sections(VENDORED_VECTORS_TOML, "[[vectors]]");
        assert_eq!(vectors.len(), 53, "expected 53 conformance vectors");
        for vec in &vectors {
            let input = unquote(field(vec, "input"));
            let expect = unquote(field(vec, "expect"));
            match expect {
                "accept" => {
                    let canonical = unquote(field(vec, "canonical"));
                    let legacy = field(vec, "legacy").parse::<bool>().unwrap();
                    let enabled_ids = parse_u16_array(field(vec, "enabled_ids"));
                    let runnable_runtime = field(vec, "runnable_runtime").parse::<bool>().unwrap();

                    let target: EvmTarget = input
                        .parse()
                        .unwrap_or_else(|e| panic!("vector `{input}` should accept, got {e}"));
                    let combo = target.combo().expect("combo");
                    assert_eq!(target.canonical(), canonical, "canonical for `{input}`");
                    assert_eq!(combo.canonical(), canonical, "combo canonical for `{input}`");
                    assert_eq!(combo.is_legacy(), legacy, "legacy for `{input}`");
                    assert_eq!(
                        combo.enabled_ids(),
                        enabled_ids.as_slice(),
                        "enabled_ids for `{input}`"
                    );
                    assert_eq!(
                        combo.runnable_runtime(),
                        runnable_runtime,
                        "runnable_runtime for `{input}`"
                    );
                }
                "reject" => {
                    let reason = unquote(field(vec, "reason"));
                    let err = input
                        .parse::<EvmTarget>()
                        .expect_err(&format!("vector `{input}` should reject ({reason})"));
                    assert!(
                        err.message().contains(reason),
                        "vector `{input}`: expected reason `{reason}` in `{err}`"
                    );
                    if reason == "conflicting_opcodes" {
                        assert_eq!(err.code(), DiagnosticCode::EVM_OPCODE_CONFLICT);
                    } else {
                        assert_eq!(err.code(), DiagnosticCode::EVM_PROPOSAL_OPTION);
                    }
                }
                other => panic!("unexpected expect value `{other}` for `{input}`"),
            }
        }
    }

    #[test]
    fn target_feature_flags_and_txparam_sig_hash() {
        for raw in [
            "bogota@70b153fe",
            "bogota@latest",
            "bogota@70b153fe+12932",
            "bogota@70b153fe+12907",
        ] {
            let target: EvmTarget = raw.parse().unwrap();
            assert!(target.has_variable_claims(), "{raw}");
            assert!(target.has_vouch(), "{raw}");
            assert!(!target.has_txparam_sig_hash(), "{raw}");
            assert!(target.proposal_opcode("vouch").unwrap().is_some(), "{raw}");
            assert!(target.check_txparam_selector(0x08).is_err(), "{raw}");
            assert!(target.check_txparam_selector(0x00).is_ok(), "{raw}");
        }

        let pr12845: EvmTarget = "bogota@c3fefb29".parse().unwrap();
        assert!(pr12845.has_variable_claims());
        assert!(!pr12845.has_vouch());
        assert!(!pr12845.has_txparam_sig_hash());
        assert!(pr12845.proposal_opcode("vouch").is_err());
        assert!(pr12845.check_txparam_selector(0x08).is_err());

        for raw in ["bogota", "hegota-devnet-0", "bogota+8141"] {
            let target: EvmTarget = raw.parse().unwrap();
            assert_eq!(target.canonical(), "bogota");
            assert_eq!(target, EvmTarget::from(EvmVersion::Bogota));
            assert!(!target.has_variable_claims(), "{raw}");
            assert!(!target.has_vouch(), "{raw}");
            assert!(target.has_txparam_sig_hash(), "{raw}");
            assert!(target.proposal_opcode("vouch").is_err(), "{raw}");
            assert!(target.check_txparam_selector(0x08).is_ok(), "{raw}");
        }

        let pq40: EvmTarget = "bogota+12930+12931+12932".parse().unwrap();
        assert!(pq40.has_variable_claims());
        assert!(!pq40.has_vouch());
        assert!(pq40.has_txparam_sig_hash());
        assert!(pq40.check_txparam_selector(0x08).is_ok());
    }
}
