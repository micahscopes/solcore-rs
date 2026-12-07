pragma solcore;

import * from std;
import { txparam, hasclaim, approve_ } from std.opcodes;

export {
    txParamType,
    txParamNonce,
    txParamSender,
    txParamMaxPriorityFeePerGas,
    txParamMaxFee,
    txParamBlobCount,
    txParamSigHash,
    txParamFrameCount,
    txParamCurrentFrameIndex,
    txParamStateGasLeft,
    frameParamResolvedTarget,
    frameParamExecutionGasLimit,
    frameParamMode,
    frameParamFlags,
    frameParamDataLength,
    frameParamStatus,
    frameParamAllowedScope,
    frameParamAtomicBatch,
    frameParamValue,
    frameParamStateGasLimit,
    frameParamExecutionGasUsed,
    frameParamStateGasUsed,
    approvePayment,
    approveExecution,
    approveExecutionAndPayment,
    frameModeDefault,
    frameModeVerify,
    frameModeSender,
    frameModeProof,
    entryPoint,
    secp256k1Verifier,
    p256Verifier,
    leanSphincsVerifier,
    txSigHash,
    txSender,
    frameCount,
    currentFrameIndex,
    hasClaim,
    approveFrame
};

// --- EIP-8141 (frame transactions) ---
// https://eips.ethereum.org/EIPS/eip-8141
//
// The values below follow the draft of 2026-12-05. The verifier addresses are
// provisional devnet assignments. The opcodes need an EVM target of `bogota`
// (Sonatina backend with `--evm-version bogota`).
//
// The language has no module-level constants, so every named constant is a
// function without arguments.

// --- TXPARAM identifiers ---
function txParamType() returns (word) {
    return 0x00;
}
function txParamNonce() returns (word) {
    return 0x01;
}
function txParamSender() returns (word) {
    return 0x02;
}
function txParamMaxPriorityFeePerGas() returns (word) {
    return 0x03;
}
function txParamMaxFee() returns (word) {
    return 0x04;
}
function txParamBlobCount() returns (word) {
    return 0x07;
}
function txParamSigHash() returns (word) {
    return 0x08;
}
function txParamFrameCount() returns (word) {
    return 0x09;
}
function txParamCurrentFrameIndex() returns (word) {
    return 0x0a;
}
function txParamStateGasLeft() returns (word) {
    return 0x0b;
}

// --- FRAMEPARAM identifiers ---
function frameParamResolvedTarget() returns (word) {
    return 0x00;
}
function frameParamExecutionGasLimit() returns (word) {
    return 0x01;
}
function frameParamMode() returns (word) {
    return 0x02;
}
function frameParamFlags() returns (word) {
    return 0x03;
}
function frameParamDataLength() returns (word) {
    return 0x04;
}
function frameParamStatus() returns (word) {
    return 0x05;
}
function frameParamAllowedScope() returns (word) {
    return 0x06;
}
function frameParamAtomicBatch() returns (word) {
    return 0x07;
}
function frameParamValue() returns (word) {
    return 0x08;
}
function frameParamStateGasLimit() returns (word) {
    return 0x09;
}
function frameParamExecutionGasUsed() returns (word) {
    return 0x0a;
}
function frameParamStateGasUsed() returns (word) {
    return 0x0b;
}

// --- APPROVE scopes (bitmask) ---
function approvePayment() returns (word) {
    return 1;
}
function approveExecution() returns (word) {
    return 2;
}
function approveExecutionAndPayment() returns (word) {
    return 3;
}

// --- Frame modes ---
function frameModeDefault() returns (word) {
    return 0;
}
function frameModeVerify() returns (word) {
    return 1;
}
function frameModeSender() returns (word) {
    return 2;
}
function frameModeProof() returns (word) {
    return 3;
}

// --- Addresses ---
// ENTRY_POINT.
function entryPoint() returns (address) {
    return address(0xaa);
}
// SECP256K1_VERIFIER (provisional).
function secp256k1Verifier() returns (address) {
    return address(0x81a1);
}
// P256_VERIFIER (provisional).
function p256Verifier() returns (address) {
    return address(0x81a2);
}
// LEANSPHINCS_VERIFIER (provisional).
function leanSphincsVerifier() returns (address) {
    return address(0x81a3);
}

// --- Typed access ---

// The canonical signature hash of the current frame transaction. Halts outside
// a frame transaction.
function txSigHash() returns (bytes32) {
    return bytes32(txparam(txParamSigHash()));
}

// The sender of the current frame transaction.
function txSender() returns (address) {
    return address(txparam(txParamSender()));
}

// The number of frames of the current frame transaction.
function frameCount() returns (uint256) {
    return uint256(txparam(txParamFrameCount()));
}

// The index of the frame that is executing.
function currentFrameIndex() returns (uint256) {
    return uint256(txparam(txParamCurrentFrameIndex()));
}

// Whether some proof frame of the transaction proves the claim
// (verifier, key, digest). The result is only as sound as the verifier, so pass
// a verifier that is trusted.
function hasClaim(verifier: address, key: bytes32, digest: bytes32) returns (bool) {
    return tobool(hasclaim(Typedef.rep(verifier), Typedef.rep(key), Typedef.rep(digest)));
}

// Ends the current call successfully with empty return data and approves
// `scope` (1 payment, 2 execution, 3 both). Execution does not continue after
// the instruction.
function approveFrame(scope: uint256) returns (()) {
    return approve_(0, 0, Typedef.rep(scope));
}
