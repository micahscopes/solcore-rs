pragma solcore;

export {
    frameModeAssert,
    txTraceBalanceCount,
    txTraceSlotCount,
    txTraceCodeCount,
    txTraceNonceCount,
    txTraceBalanceAddress,
    txTraceBalanceBefore,
    txTraceBalanceAfter,
    txTraceSlotAddress,
    txTraceSlotBefore,
    txTraceSlotAfter,
    txTraceSlotKey,
    txTraceCodeAddress,
    txTraceCodeHashBefore,
    txTraceCodeHashAfter,
    txTraceNonceAddress,
    txTraceNonceBefore,
    txTraceNonceAfter,
    txTraceEventCount,
    txTraceEventAddress,
    txTraceEventTopicCount,
    txTraceEventTopic0,
    txTraceEventTopic1,
    txTraceEventTopic2,
    txTraceEventTopic3,
    txTraceEventDataLength,
    txTraceMaxCost,
    txTracePayer
};

// --- EIP-7906 (transaction trace) ---
// https://eips.ethereum.org/EIPS/eip-7906
//
// The values below follow the draft and may change. The opcodes TXTRACE and
// EVENTDATACOPY build on frame transactions (EIP-8141), halt unless they run in
// an assertion frame, and need an EVM target of `bogota` (Sonatina backend with
// `--evm-version bogota`).
//
// The language has no module-level constants, so every named constant is a
// function without arguments.

// --- Frame mode ---
// The `ASSERT` frame mode (EIP-7906), in which TXTRACE and EVENTDATACOPY run.
function frameModeAssert() returns (word) {
    return 4;
}

// --- TXTRACE parameters ---
// `txtrace(param, index)` reads the net change of the transaction so far:
// entries of changed balances, storage slots, code hashes and nonces, then the
// events. The count and payment parameters take index 0. The other parameters
// take the index of an entry, and halt when no such entry exists.

// Number of accounts whose balance changed.
function txTraceBalanceCount() returns (word) {
    return 0x00;
}
// Number of storage slots whose value changed.
function txTraceSlotCount() returns (word) {
    return 0x01;
}
// Number of accounts whose code hash changed.
function txTraceCodeCount() returns (word) {
    return 0x02;
}
// Number of accounts whose nonce changed.
function txTraceNonceCount() returns (word) {
    return 0x03;
}
// Address of the balance entry.
function txTraceBalanceAddress() returns (word) {
    return 0x04;
}
// Balance of the entry before the transaction.
function txTraceBalanceBefore() returns (word) {
    return 0x05;
}
// Balance of the entry now.
function txTraceBalanceAfter() returns (word) {
    return 0x06;
}
// Address of the storage slot entry.
function txTraceSlotAddress() returns (word) {
    return 0x07;
}
// Value of the slot before the transaction.
function txTraceSlotBefore() returns (word) {
    return 0x08;
}
// Value of the slot now.
function txTraceSlotAfter() returns (word) {
    return 0x09;
}
// Key of the slot.
function txTraceSlotKey() returns (word) {
    return 0x0a;
}
// Address of the code entry.
function txTraceCodeAddress() returns (word) {
    return 0x0b;
}
// Code hash before the transaction.
function txTraceCodeHashBefore() returns (word) {
    return 0x0c;
}
// Code hash now.
function txTraceCodeHashAfter() returns (word) {
    return 0x0d;
}
// Address of the nonce entry.
function txTraceNonceAddress() returns (word) {
    return 0x0e;
}
// Nonce before the transaction.
function txTraceNonceBefore() returns (word) {
    return 0x0f;
}
// Nonce now.
function txTraceNonceAfter() returns (word) {
    return 0x10;
}
// Number of events (logs) of the frames that completed.
function txTraceEventCount() returns (word) {
    return 0x11;
}
// Address that emitted the event.
function txTraceEventAddress() returns (word) {
    return 0x12;
}
// Number of topics of the event.
function txTraceEventTopicCount() returns (word) {
    return 0x13;
}
// Topic 0 of the event. Halts when the event has no such topic.
function txTraceEventTopic0() returns (word) {
    return 0x14;
}
// Topic 1 of the event. Halts when the event has no such topic.
function txTraceEventTopic1() returns (word) {
    return 0x15;
}
// Topic 2 of the event. Halts when the event has no such topic.
function txTraceEventTopic2() returns (word) {
    return 0x16;
}
// Topic 3 of the event. Halts when the event has no such topic.
function txTraceEventTopic3() returns (word) {
    return 0x17;
}
// Length in bytes of the data of the event.
function txTraceEventDataLength() returns (word) {
    return 0x18;
}
// Escrow of the payer (maximum cost of the transaction). Index 0.
function txTraceMaxCost() returns (word) {
    return 0x19;
}
// Payer of the transaction, or 0 before any frame approved payment. Index 0.
function txTracePayer() returns (word) {
    return 0x1a;
}
