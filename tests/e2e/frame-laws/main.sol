pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import { frameModeAssert } from std.eip7906;
import * from std.frame;
import { leanSphincsVerifier, p256Verifier, secp256k1Verifier } from std.eip8141;

// The laws of grants, verdicts, claims and shapes (frame transaction library).
// Nothing here executes a frame instruction: shapes are matched against a fake
// view of a frame list.

// One frame list for the shape tests: frame j is byte j of `packed` (bits 0-1
// mode, bits 2-3 requested scope, bit 4 "target is this account",
// bit 5 ASSERT mode).
enum FakeFrames {
    FakeFrames(word, uint256, uint256)
}

function ownTestAddress() returns (address) {
    return address(0xacc0);
}

function otherTestAddress() returns (address) {
    return address(0xbeef);
}

function symbolCount() returns (word) {
    return 11;
}

function frameByte(packed: word, index: word) returns (word) {
    return (packed >> (index * 8)) & 0xff;
}

function frameByteScope(encoded: word) returns (word) {
    return (encoded >> 2) & 3;
}

function frameByteTargetsSelf(encoded: word) returns (bool) {
    return ((encoded >> 4) & 1) == 1;
}

function fakeByte(f: FakeFrames, i: uint256) returns (word) {
    match (f) {
        case FakeFrames(packed, _, _) {
            return frameByte(packed, Typedef.rep(i));
        }
    }
}

impl TxView<FakeFrames> {
    function sigHash(ctx: FakeFrames) returns (bytes32) {
        return bytes32(0);
    }
    function sender(ctx: FakeFrames) returns (address) {
        return address(0);
    }
    function maxFee(ctx: FakeFrames) returns (uint256) {
        return 0;
    }
    function frameCount(ctx: FakeFrames) returns (uint256) {
        match (ctx) {
            case FakeFrames(_, n, _) {
                return n;
            }
        }
    }
    function current(ctx: FakeFrames) returns (uint256) {
        match (ctx) {
            case FakeFrames(_, _, c) {
                return c;
            }
        }
    }
    function frameMode(ctx: FakeFrames, i: uint256) returns (word) {
        if ((fakeByte(ctx, i) & 0x20) != 0) {
            return frameModeAssert();
        }
        return fakeByte(ctx, i) & 3;
    }
    function frameTarget(ctx: FakeFrames, i: uint256) returns (address) {
        if (frameByteTargetsSelf(fakeByte(ctx, i))) {
            return ownTestAddress();
        }
        return otherTestAddress();
    }
    function frameScope(ctx: FakeFrames, i: uint256) returns (word) {
        return frameByteScope(fakeByte(ctx, i));
    }
    function frameValue(ctx: FakeFrames, i: uint256) returns (uint256) {
        return 0;
    }
    function frameWord(ctx: FakeFrames, i: uint256, offset: uint256) returns (word) {
        return 0;
    }
    function thisAddress(ctx: FakeFrames) returns (address) {
        return ownTestAddress();
    }
    function hasClaim(ctx: FakeFrames, claim: Claim) returns (bool) {
        return false;
    }
}

function secpTestKey() returns (address) {
    return address(0x7e5f4552091a69125d5dfcb7b8c2659029395bdf);
}

// The byte of frame symbol `s` (0 DEFAULT, 1 SENDER, 2 PROOF, then VERIFY with
// scope (s - 3) / 2 and target self when (s - 3) % 2 is 1).
function symbolByte(s: word) returns (word) {
    if (s == 0) {
        return 0;
    }
    if (s == 1) {
        return 2;
    }
    if (s == 2) {
        return 3;
    }
    let k: word = s - 3;
    return 1 | ((k / 2) << 2) | ((k % 2) << 4);
}

// Reference predicates: the number of leading PROOF frames, then a direct
// reading of the rules.
function leadingProofs(packed: word, n: word) returns (word) {
    let a: word = 0;
    let go: bool = true;
    for (; go;) {
        go = false;
        if (a < n) {
            if (((packed >> (a * 8)) & 3) == 3) {
                a = a + 1;
                go = true;
            }
        }
    }
    return a;
}

// Every frame from `from` on is DEFAULT (0) or SENDER (2).
function onlyActions(packed: word, n: word, from: word) returns (bool) {
    let ok: bool = true;
    for (let j: word = from; j < n; j += 1) {
        let m: word = (packed >> (j * 8)) & 3;
        if (m == 1) {
            ok = false;
        }
        if (m == 3) {
            ok = false;
        }
    }
    return ok;
}

function refSelfPaid(packed: word, n: word, cur: word) returns (bool) {
    let a: word = leadingProofs(packed, n);
    if (a < n) {
        let b: word = frameByte(packed, a);
        if ((b & 3) == 1) {
            if (frameByteScope(b) == 3) {
                if (frameByteTargetsSelf(b)) {
                    if (a == cur) {
                        return onlyActions(packed, n, a + 1);
                    }
                }
            }
        }
    }
    return false;
}

function refSponsored(packed: word, n: word, cur: word) returns (bool) {
    let a: word = leadingProofs(packed, n);
    if (a + 1 < n) {
        let b: word = frameByte(packed, a);
        if ((b & 3) == 1) {
            if (frameByteScope(b) == 2) {
                if (((b >> 4) & 1) == 1) {
                    if (a == cur) {
                        let y: word = frameByte(packed, a + 1);
                        if ((y & 3) == 1) {
                            if (frameByteScope(y) == 1) {
                                return onlyActions(packed, n, a + 2);
                            }
                        }
                    }
                }
            }
        }
    }
    return false;
}

// 0 on a disagreement, otherwise 1; the match counts go through the arrays
// of the caller as (selfPaid, sponsored, either) in `counts`.
function checkSlice(n: word, first: word, expectedCases: word, expectedSelfPaid: word, expectedSponsored: word) returns (uint256) {
    let total: word = 1;
    for (let i: word = 0; i < n; i += 1) {
        total = total * symbolCount();
    }
    // `first` below 11 restricts the lists to those whose frame 0 has that symbol.
    let step: word = 1;
    let start: word = 0;
    if (first < symbolCount()) {
        step = symbolCount();
        start = first;
    }
    let cases: word = 0;
    let selfPaid: word = 0;
    let sponsored: word = 0;
    let either: word = 0;
    let ok: bool = true;
    for (let x: word = start; x < total; x += step) {
        let packed: word = 0;
        let rest: word = x;
        for (let j: word = 0; j < n; j += 1) {
            packed = packed | (symbolByte(rest % symbolCount()) << (j * 8));
            rest = rest / symbolCount();
        }
        for (let cur: word = 0; cur < n; cur += 1) {
            if (((packed >> (cur * 8)) & 3) == 1) {
                cases += 1;
                let f: FakeFrames = FakeFrames(packed, uint256(n), uint256(cur));
                let sp: bool = Shape.matches(@SelfPaid, f);
                let sd: bool = Shape.matches(@Sponsored, f);
                let se: bool = Shape.matches(@SelfOrSponsored, f);
                let rp: bool = refSelfPaid(packed, n, cur);
                let rd: bool = refSponsored(packed, n, cur);
                if (frombool(sp) != frombool(rp)) {
                    ok = false;
                }
                if (frombool(sd) != frombool(rd)) {
                    ok = false;
                }
                if (frombool(se) != frombool(rp || rd)) {
                    ok = false;
                }
                selfPaid += frombool(sp);
                sponsored += frombool(sd);
                either += frombool(se);
            }
        }
    }
    if (cases != expectedCases) {
        ok = false;
    }
    if (selfPaid != expectedSelfPaid) {
        ok = false;
    }
    if (sponsored != expectedSponsored) {
        ok = false;
    }
    if (either != expectedSelfPaid + expectedSponsored) {
        ok = false;
    }
    return uint256(frombool(ok));
}

// The expected `approvedScope` of Appendix S.3: the requested scope `r` against
// the grant with scope word `g`.
function tableApproved(r: word, g: word) returns (word) {
    if (r == 1) {
        if (g == 1) {
            return 1;
        }
        if (g == 3) {
            return 1;
        }
        return 0;
    }
    if (r == 2) {
        if (g == 2) {
            return 2;
        }
        if (g == 3) {
            return 2;
        }
        return 0;
    }
    if (r == 3) {
        if (g == 3) {
            return 3;
        }
        return 0;
    }
    return 0;
}

contract FrameLaws {
    // G1: meet is intersection.
    // #[() -> 1]
    function meetIsIntersection() public returns (uint256) {
        let ok: bool = true;
        for (let a: word = 0; a < 4; a += 1) {
            for (let b: word = 0; b < 4; b += 1) {
                let g: Grant = grantFromScope(a);
                let h: Grant = grantFromScope(b);
                if (scopeWord(g & h) != (a & b)) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // G2: join is union.
    // #[() -> 1]
    function joinIsUnion() public returns (uint256) {
        let ok: bool = true;
        for (let a: word = 0; a < 4; a += 1) {
            for (let b: word = 0; b < 4; b += 1) {
                let g: Grant = grantFromScope(a);
                let h: Grant = grantFromScope(b);
                if (scopeWord(g | h) != (a | b)) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // G3: lattice laws, for all 64 triples.
    // #[() -> 1]
    function latticeLaws() public returns (uint256) {
        let ok: bool = true;
        let none: Grant = grantNone();
        let both: Grant = grantBoth();
        for (let a: word = 0; a < 4; a += 1) {
            for (let b: word = 0; b < 4; b += 1) {
                for (let c: word = 0; c < 4; c += 1) {
                    let g: Grant = grantFromScope(a);
                    let h: Grant = grantFromScope(b);
                    let k: Grant = grantFromScope(c);
                    if (!((g & h) == (h & g))) {
                        ok = false;
                    }
                    if (!((g | h) == (h | g))) {
                        ok = false;
                    }
                    if (!(((g & h) & k) == (g & (h & k)))) {
                        ok = false;
                    }
                    if (!(((g | h) | k) == (g | (h | k)))) {
                        ok = false;
                    }
                    if (!((g & g) == g)) {
                        ok = false;
                    }
                    if (!((g | g) == g)) {
                        ok = false;
                    }
                    if (!((g & (g | h)) == g)) {
                        ok = false;
                    }
                    if (!((g | (g & h)) == g)) {
                        ok = false;
                    }
                    if (!((g & (h | k)) == ((g & h) | (g & k)))) {
                        ok = false;
                    }
                    if (!((g | none) == g)) {
                        ok = false;
                    }
                    if (!((g & both) == g)) {
                        ok = false;
                    }
                }
            }
        }
        return uint256(frombool(ok));
    }

    // G4: scope words round-trip; the named grants have the documented words.
    // #[() -> 1]
    function scopeWordsRoundTrip() public returns (uint256) {
        let ok: bool = true;
        for (let w: word = 0; w < 4; w += 1) {
            if (scopeWord(grantFromScope(w)) != w) {
                ok = false;
            }
            let g: Grant = grantFromScope(w);
            if (!(grantFromScope(scopeWord(g)) == g)) {
                ok = false;
            }
        }
        if (scopeWord(grantNone()) != 0) {
            ok = false;
        }
        if (scopeWord(grantPayment()) != 1) {
            ok = false;
        }
        if (scopeWord(grantExecution()) != 2) {
            ok = false;
        }
        if (scopeWord(grantBoth()) != 3) {
            ok = false;
        }
        if (scopeWord(grantAllIf(true)) != 3) {
            ok = false;
        }
        if (scopeWord(grantAllIf(false)) != 0) {
            ok = false;
        }
        if (scopeWord(grantExecutionIf(true)) != 2) {
            ok = false;
        }
        if (scopeWord(grantPaymentIf(true)) != 1) {
            ok = false;
        }
        if (frombool(covers(grantBoth(), grantExecution())) != 1) {
            ok = false;
        }
        if (frombool(covers(grantExecution(), grantBoth())) != 0) {
            ok = false;
        }
        return uint256(frombool(ok));
    }

    // D1: the delivery decision against the table.
    // #[() -> 1]
    function deliveryTable() public returns (uint256) {
        let ok: bool = true;
        for (let r: word = 0; r < 4; r += 1) {
            for (let g: word = 0; g < 4; g += 1) {
                if (approvedScope(r, grantFromScope(g)) != tableApproved(r, g)) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // D2: delivery respects meet.
    // #[() -> 1]
    function deliveryRespectsMeet() public returns (uint256) {
        let ok: bool = true;
        for (let r: word = 1; r < 4; r += 1) {
            for (let a: word = 0; a < 4; a += 1) {
                for (let b: word = 0; b < 4; b += 1) {
                    let g: Grant = grantFromScope(a);
                    let h: Grant = grantFromScope(b);
                    let both: word = frombool(approvedScope(r, g & h) != 0);
                    let each: word = frombool(approvedScope(r, g) != 0 && approvedScope(r, h) != 0);
                    if (both != each) {
                        ok = false;
                    }
                }
            }
        }
        return uint256(frombool(ok));
    }

    // D3: join is per scope (documented, not a defect).
    // #[() -> 1]
    function joinIsPerScope() public returns (uint256) {
        let ok: bool = true;
        if (approvedScope(3, grantExecution() | grantPayment()) != 3) {
            ok = false;
        }
        if (approvedScope(3, grantExecution()) != 0) {
            ok = false;
        }
        if (approvedScope(3, grantPayment()) != 0) {
            ok = false;
        }
        return uint256(frombool(ok));
    }

    // V1: verdicts conjoin, with `holds(true)` as the identity.
    // #[() -> 1]
    function verdictsConjoin() public returns (uint256) {
        let ok: bool = true;
        for (let a: word = 0; a < 2; a += 1) {
            for (let b: word = 0; b < 2; b += 1) {
                let v: Verdict = holds(tobool(a)) & holds(tobool(b));
                if (frombool(held(v)) != (a & b)) {
                    ok = false;
                }
                if (!((holds(true) & holds(tobool(a))) == holds(tobool(a)))) {
                    ok = false;
                }
            }
        }
        return uint256(frombool(ok));
    }

    // C1: a claim made from a verifier type has that verifier's address, the
    // key's word and the message.
    // #[() -> 1]
    function claimOfFields() public returns (uint256) {
        let ok: bool = true;
        let k: bytes32 = bytes32(0x1234);
        let c: Claim = claimOf(@LeanSphincs, SphincsKey(k), Msg.SigHash);
        if (!(claimVerifier(c) == leanSphincsVerifier())) {
            ok = false;
        }
        if (!(claimKey(c) == k)) {
            ok = false;
        }
        match (claimMsg(c)) {
            case Msg.SigHash {
            }
            case Msg.Explicit(_) {
                ok = false;
            }
        }
        let s: Claim = claimOf(@Secp256k1, secpTestKey(), Msg.Explicit(bytes32(5)));
        if (!(claimVerifier(s) == secp256k1Verifier())) {
            ok = false;
        }
        if (!(claimKey(s) == bytes32(Typedef.rep(secpTestKey())))) {
            ok = false;
        }
        match (claimMsg(s)) {
            case Msg.SigHash {
                ok = false;
            }
            case Msg.Explicit(w) {
                if (!(w == bytes32(5))) {
                    ok = false;
                }
            }
        }
        let p: Claim = claimOf(@P256, p256KeyFromPoint(bytes32(1), bytes32(2)), Msg.SigHash);
        if (!(claimVerifier(p) == p256Verifier())) {
            ok = false;
        }
        return uint256(frombool(ok));
    }

    // S1: shape matching agrees with the reference predicates on every frame
    // list of length 1 and 2, with the match counts of Appendix S.4.
    // #[() -> 1]
    function shapesLength1() public returns (uint256) {
        return checkSlice(1, symbolCount(), 8, 1, 0);
    }

    // #[() -> 1]
    function shapesLength2() public returns (uint256) {
        return checkSlice(2, symbolCount(), 176, 3, 2);
    }

    // Length 3 is split by the symbol of frame 0 so that each call stays within
    // the gas of one call: 11 slices. Frame 0 symbol 2 is PROOF, 8 is VERIFY
    // with scope 2 (execution) for this account, 10 is VERIFY with scope 3.
    // Every slice has 176 cases from the positions 1 and 2, and 121 more when
    // frame 0 is a VERIFY frame (symbols 3 to 10). SelfPaid matches 3 lists
    // after a PROOF and 4 after symbol 10; Sponsored 2 after a PROOF and 4
    // after symbol 8; the slices sum to 2904 cases, 7 and 6 matches.
    // #[() -> 1]
    function shapesLength3First0() public returns (uint256) {
        return checkSlice(3, 0, 176, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First1() public returns (uint256) {
        return checkSlice(3, 1, 176, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First2() public returns (uint256) {
        return checkSlice(3, 2, 176, 3, 2);
    }

    // #[() -> 1]
    function shapesLength3First3() public returns (uint256) {
        return checkSlice(3, 3, 297, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First4() public returns (uint256) {
        return checkSlice(3, 4, 297, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First5() public returns (uint256) {
        return checkSlice(3, 5, 297, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First6() public returns (uint256) {
        return checkSlice(3, 6, 297, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First7() public returns (uint256) {
        return checkSlice(3, 7, 297, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First8() public returns (uint256) {
        return checkSlice(3, 8, 297, 0, 4);
    }

    // #[() -> 1]
    function shapesLength3First9() public returns (uint256) {
        return checkSlice(3, 9, 297, 0, 0);
    }

    // #[() -> 1]
    function shapesLength3First10() public returns (uint256) {
        return checkSlice(3, 10, 297, 4, 0);
    }

    // The same transactions match before a trailing ASSERT frame is added.
    // #[() -> 1]
    function standardShapesRefuseTrailingAssert() public returns (uint256) {
        let selfPaid = FakeFrames(0x001d, 2, 0);
        let sponsored = FakeFrames(0x000519, 3, 0);
        let selfPaidWithAssert = FakeFrames(0x20001d, 3, 0);
        let sponsoredWithAssert = FakeFrames(0x20000519, 4, 0);
        return uint256(frombool(
                Shape.matches(@SelfPaid, selfPaid) &&
                Shape.matches(@Sponsored, sponsored) &&
                Shape.matches(@SelfOrSponsored, selfPaid) &&
                Shape.matches(@SelfOrSponsored, sponsored) &&
                !Shape.matches(@SelfPaid, selfPaidWithAssert) &&
                !Shape.matches(@Sponsored, sponsoredWithAssert) &&
                !Shape.matches(@SelfOrSponsored, selfPaidWithAssert) &&
                !Shape.matches(@SelfOrSponsored, sponsoredWithAssert)
            ));
    }

    // S2 (positive part): the standard shapes are well formed.
    // #[() -> 1]
    function standardShapesAreWellFormed() public returns (uint256) {
        let ok: bool = true;
        if (Shape.violation(@SelfPaid) != 0) {
            ok = false;
        }
        if (Shape.violation(@Sponsored) != 0) {
            ok = false;
        }
        if (Shape.violation(@SelfOrSponsored) != 0) {
            ok = false;
        }
        return uint256(frombool(ok));
    }
}
