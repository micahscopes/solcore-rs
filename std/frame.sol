pragma solcore;

import * from std;
import { txparam, frameparam, framedataload, hasclaim, caller, keccak256, mstore } from std.opcodes;
import {
    txParamSender,
    txParamMaxFee,
    txParamSigHash,
    txParamFrameCount,
    txParamCurrentFrameIndex,
    frameParamResolvedTarget,
    frameParamMode,
    frameParamAllowedScope,
    frameParamValue,
    frameModeDefault,
    frameModeVerify,
    frameModeSender,
    frameModeProof,
    entryPoint,
    secp256k1Verifier,
    p256Verifier,
    leanSphincsVerifier
} from std.eip8141;
import * from std.delivery;
import { MethodArgsSig, SigString } from std.dispatch;

// The typed layer over the raw frame transaction instructions (EIP-8141).
//
// A handler's context is a value only this module can make (`Verify<s>` and
// `SelfCall` are exported without their constructors), and it makes one only
// where that context holds: `enterVerify` for a VERIFY frame of a transaction
// that matches the shape `s`, `enterSelf` for a call from the account itself.
// A function that takes one can therefore only run where it holds.
export {
    Msg(*),
    Claim,
    claimVerifier,
    claimKey,
    claimMsg,
    Secp256k1,
    P256,
    LeanSphincs,
    SphincsKey(*),
    P256Key(*),
    p256KeyFromPoint,
    Verifier,
    claimOf,
    TxView,
    proves,
    Verify,
    SelfCall,
    enterVerify,
    enterSelf,
    inVerifyFrame,
    Slot,
    Shape,
    RequestedScope,
    Exec,
    Pay,
    ExecPay,
    Proofs,
    This,
    Payer,
    Body,
    Then,
    Whole,
    Either,
    SelfPaid,
    Sponsored,
    SelfOrSponsored,
    shapeCheck,
    shapeViolation,
    shapeRule,
    noMatch
};

// --- Claims ---

// The message of a claim. Zero cannot stand for the signature hash.
enum Msg {
    SigHash,
    Explicit(bytes32)
}

// A claim: (verifier address, key word, message). Its constructor is not
// exported, so a claim can only be made from a verifier type (`claimOf`).
enum Claim {
    Claim(address, bytes32, Msg)
}

function claimVerifier(c: Claim) returns (address) {
    match (c) {
        case Claim(v, _, _) {
            return v;
        }
    }
}

function claimKey(c: Claim) returns (bytes32) {
    match (c) {
        case Claim(_, k, _) {
            return k;
        }
    }
}

function claimMsg(c: Claim) returns (Msg) {
    match (c) {
        case Claim(_, _, m) {
            return m;
        }
    }
}

// --- Verifiers and keys ---

enum Secp256k1 {}
enum P256 {}
enum LeanSphincs {}

enum SphincsKey {
    SphincsKey(bytes32)
}

// A P-256 key, as the low 20 bytes of keccak256(qx ++ qy).
enum P256Key {
    P256Key(address)
}

function p256KeyFromPoint(qx: bytes32, qy: bytes32) returns (P256Key) {
    mstore(0, Typedef.rep(qx));
    mstore(32, Typedef.rep(qy));
    let h: word = keccak256(0, 64);
    return P256Key(address(h & 0xffffffffffffffffffffffffffffffffffffffff));
}

// A verifier type fixes its address, the type of its keys and its proof length.
trait Verifier<v, k> {
    function verifierAddress(p: Proxy<v>) returns (address);
    function keyWord(p: Proxy<v>, key: k) returns (bytes32);
    function proofLength(p: Proxy<v>) returns (uint256);
}

impl Verifier<Secp256k1, address> {
    function verifierAddress(p: Proxy<Secp256k1>) returns (address) {
        return secp256k1Verifier();
    }
    function keyWord(p: Proxy<Secp256k1>, key: address) returns (bytes32) {
        return bytes32(Typedef.rep(key));
    }
    function proofLength(p: Proxy<Secp256k1>) returns (uint256) {
        return 65;
    }
}

impl Verifier<P256, P256Key> {
    function verifierAddress(p: Proxy<P256>) returns (address) {
        return p256Verifier();
    }
    function keyWord(p: Proxy<P256>, key: P256Key) returns (bytes32) {
        match (key) {
            case P256Key(a) {
                return bytes32(Typedef.rep(a));
            }
        }
    }
    function proofLength(p: Proxy<P256>) returns (uint256) {
        return 128;
    }
}

impl Verifier<LeanSphincs, SphincsKey> {
    function verifierAddress(p: Proxy<LeanSphincs>) returns (address) {
        return leanSphincsVerifier();
    }
    function keyWord(p: Proxy<LeanSphincs>, key: SphincsKey) returns (bytes32) {
        match (key) {
            case SphincsKey(w) {
                return w;
            }
        }
    }
    function proofLength(p: Proxy<LeanSphincs>) returns (uint256) {
        return 7740;
    }
}

// The claim that `key` authorized `m` under verifier `v`.
function claimOf<v, k>(p: Proxy<v>, key: k, m: Msg) returns (Claim) where v: Verifier<k> {
    return Claim(Verifier.verifierAddress(p), Verifier.keyWord(p, key), m);
}

// --- What validation may read ---

// The transaction as validation sees it. A class over the context type, so a
// test can give its own instance.
trait TxView<c> {
    function sigHash(ctx: c) returns (bytes32);
    function sender(ctx: c) returns (address);
    function maxFee(ctx: c) returns (uint256);
    function frameCount(ctx: c) returns (uint256);
    function current(ctx: c) returns (uint256);
    function frameMode(ctx: c, i: uint256) returns (word);
    function frameTarget(ctx: c, i: uint256) returns (address);
    function frameScope(ctx: c, i: uint256) returns (word);
    function frameValue(ctx: c, i: uint256) returns (uint256);
    function frameWord(ctx: c, i: uint256, offset: uint256) returns (word);
    function thisAddress(ctx: c) returns (address);
    function hasClaim(ctx: c, claim: Claim) returns (bool);
}

// Whether the transaction proves that `key` authorized `m` under verifier `v`.
function proves<c, v, k>(ctx: c, p: Proxy<v>, key: k, m: Msg) returns (bool) where c: TxView, v: Verifier<k> {
    return TxView.hasClaim(ctx, claimOf(p, key, m));
}

// --- Contexts ---

// A VERIFY frame whose transaction matches the shape `s`: (the index of the
// current frame, the scope word the frame was asked to approve).
enum Verify<s> {
    Verify(uint256, word)
}

// A call from the account itself.
enum SelfCall {
    SelfCall
}

impl<s> TxView<Verify<s>> {
    function sigHash(ctx: Verify<s>) returns (bytes32) {
        return bytes32(txparam(txParamSigHash()));
    }
    function sender(ctx: Verify<s>) returns (address) {
        return address(txparam(txParamSender()));
    }
    function maxFee(ctx: Verify<s>) returns (uint256) {
        return uint256(txparam(txParamMaxFee()));
    }
    function frameCount(ctx: Verify<s>) returns (uint256) {
        return uint256(txparam(txParamFrameCount()));
    }
    function current(ctx: Verify<s>) returns (uint256) {
        match (ctx) {
            case Verify(i, _) {
                return i;
            }
        }
    }
    function frameMode(ctx: Verify<s>, i: uint256) returns (word) {
        return frameparam(Typedef.rep(i), frameParamMode());
    }
    function frameTarget(ctx: Verify<s>, i: uint256) returns (address) {
        return address(frameparam(Typedef.rep(i), frameParamResolvedTarget()));
    }
    function frameScope(ctx: Verify<s>, i: uint256) returns (word) {
        return frameparam(Typedef.rep(i), frameParamAllowedScope());
    }
    function frameValue(ctx: Verify<s>, i: uint256) returns (uint256) {
        return uint256(frameparam(Typedef.rep(i), frameParamValue()));
    }
    function frameWord(ctx: Verify<s>, i: uint256, offset: uint256) returns (word) {
        return framedataload(Typedef.rep(offset), Typedef.rep(i));
    }
    function thisAddress(ctx: Verify<s>) returns (address) {
        return address(ownAddress());
    }
    function hasClaim(ctx: Verify<s>, claim: Claim) returns (bool) {
        match (claim) {
            case Claim(verifier, key, m) {
                return tobool(hasclaim(Typedef.rep(verifier), Typedef.rep(key), messageWord(m)));
            }
        }
    }
}

// The executing account's address. `std.opcodes` names its wrapper `address`,
// which the type of that name would collide with.
function ownAddress() returns (word) {
    let a: word;
    assembly {
        a := address()
    }
    return a;
}

// The word a claim's message stands for in HASCLAIM: the signature hash, or
// the explicit word.
function messageWord(m: Msg) returns (word) {
    match (m) {
        case Msg.SigHash {
            return txparam(txParamSigHash());
        }
        case Msg.Explicit(w) {
            return Typedef.rep(w);
        }
    }
}

// --- Entering a context ---

// Makes the VERIFY context for shape `s`. Checks, in this order, each failing
// check reverting with its own data: the caller is the protocol's entry point
// (so no frame instruction is reached outside a frame transaction), the
// current frame is a VERIFY frame, and the frame list matches `s`. A shape
// that is not well formed does not compile.
function enterVerify<s>(p: Proxy<s>) returns (Verify<s>) where s: Shape {
    // One comptime binding per rule of the shape: when the shape breaks a rule,
    // evaluating that binding panics at compile time, and the compiler reports
    // the binding by name. The first rule broken is the only one that fails.
    let violation: comptime<word> = Shape.violation(@s);
    let shape_error_0x5301_proof_frames_come_first_then_validation_frames_then_actions: comptime<word> = shapeRule(violation, 0x5301);
    let shape_error_0x5302_the_handlers_own_frame_is_named_exactly_once: comptime<word> = shapeRule(violation, 0x5302);
    let shape_error_0x5303_a_scope_is_approved_twice: comptime<word> = shapeRule(violation, 0x5303);
    let shape_error_0x5304_payment_is_approved_before_execution: comptime<word> = shapeRule(violation, 0x5304);
    let shape_error_0x5305_the_frames_do_not_approve_both_execution_and_payment: comptime<word> = shapeRule(violation, 0x5305);
    if (caller() != Typedef.rep(entryPoint())) {
        revertNotInFrame();
    }
    let i: word = txparam(txParamCurrentFrameIndex());
    let m: word = frameparam(i, frameParamMode());
    if (m != frameModeVerify()) {
        revertWrongMode(frameModeVerify(), m);
    }
    let r: word = frameparam(i, frameParamAllowedScope());
    let v: Verify<s> = Verify(uint256(i), r);
    if (!Shape.matches(p, v)) {
        revertShapeMismatch();
    }
    return v;
}

// Makes the context of a call from the account itself.
function enterSelf() returns (SelfCall) {
    if (caller() != ownAddress()) {
        revertNotSelfCall();
    }
    return SelfCall;
}

// Whether this call is the top-level call of a VERIFY frame: the caller is the
// entry point, which no ordinary call has, and the executing frame is in VERIFY
// mode. It never halts, in a frame transaction or outside one: the frame
// instructions are reached only after the caller check, which fails in every
// ordinary call. An account that treats empty call data as its validation entry
// in a VERIFY frame and as a plain transfer anywhere else asks this first.
function inVerifyFrame() returns (bool) {
    if (caller() != Typedef.rep(entryPoint())) {
        return false;
    }
    let i: word = txparam(txParamCurrentFrameIndex());
    return frameparam(i, frameParamMode()) == frameModeVerify();
}

// --- Shapes ---

// The scopes a VERIFY frame can request.
enum Exec {}
enum Pay {}
enum ExecPay {}

trait RequestedScope<r> {
    function scope(p: Proxy<r>) returns (word);
}

impl RequestedScope<Exec> {
    function scope(p: Proxy<Exec>) returns (word) {
        return 2;
    }
}

impl RequestedScope<Pay> {
    function scope(p: Proxy<Pay>) returns (word) {
        return 1;
    }
}

impl RequestedScope<ExecPay> {
    function scope(p: Proxy<ExecPay>) returns (word) {
        return 3;
    }
}

// The failure of `take`: no frame index reaches 2^256 - 1 (a transaction has
// at most 64 frames).
function noMatch() returns (uint256) {
    return uint256(~0);
}

// One kind of run of frames in a shape. The constants describe the slot for
// the well-formedness rules (phase 0 proofs, 1 validation, 2 actions); `take`
// consumes the frames from position `at` and returns the position after them,
// or `noMatch()`.
trait Slot<t> {
    function phaseMin(p: Proxy<t>) returns (word);
    function phaseMax(p: Proxy<t>) returns (word);
    function ordered(p: Proxy<t>) returns (word);
    function thisCount(p: Proxy<t>) returns (word);
    function approves(p: Proxy<t>) returns (word);
    function doubleApproval(p: Proxy<t>) returns (word);
    function payBeforeExec(p: Proxy<t>) returns (word);
    function take<c>(p: Proxy<t>, ctx: c, at: uint256) returns (uint256) where c: TxView;
}

// A shape: a set of frame lists with the position of the handler's own frame.
trait Shape<s> {
    // 1 when the shape is well formed; otherwise a panic with the code of the
    // first rule it breaks (see `shapeCheck`).
    function wellFormed(p: Proxy<s>) returns (word);
    // 0 when the shape is well formed; otherwise the code of the first rule it
    // breaks.
    function violation(p: Proxy<s>) returns (word);
    function matches<c>(p: Proxy<s>, ctx: c) returns (bool) where c: TxView;
}

// Any number of proof frames.
enum Proofs {}
// The handler's own VERIFY frame, asking for the scope `r`.
enum This<r> {}
// Another VERIFY frame that approves payment.
enum Payer {}
// Any number of SENDER or DEFAULT frames.
enum Body {}
// `a`, then `b` from where `a` stopped.
enum Then<a, b> {}
// The slot sequence `t` consumes the whole frame list.
enum Whole<t> {}
// A union of whole frame lists.
enum Either<a, b> {}

impl Slot<Proofs> {
    function phaseMin(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function phaseMax(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function ordered(p: Proxy<Proofs>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function approves(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function doubleApproval(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<Proofs>) returns (word) {
        return 0;
    }
    function take<c>(p: Proxy<Proofs>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        return skipModes(ctx, at, frameModeProof(), frameModeProof());
    }
}

impl<r> Slot<This<r>> where r: RequestedScope {
    function phaseMin(p: Proxy<This<r>>) returns (word) {
        return 1;
    }
    function phaseMax(p: Proxy<This<r>>) returns (word) {
        return 1;
    }
    function ordered(p: Proxy<This<r>>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<This<r>>) returns (word) {
        return 1;
    }
    function approves(p: Proxy<This<r>>) returns (word) {
        return RequestedScope.scope(@r);
    }
    function doubleApproval(p: Proxy<This<r>>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<This<r>>) returns (word) {
        if (RequestedScope.scope(@r) == 1) {
            return 1;
        }
        return 0;
    }
    function take<c>(p: Proxy<This<r>>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        if (frameExists(ctx, at)) {
            if (isCurrentFrame(ctx, at)) {
                if (frameIsOwn(ctx, at)) {
                    if (verifyFrameAsks(ctx, at, RequestedScope.scope(@r))) {
                        return nextFrame(at);
                    }
                }
            }
        }
        return noMatch();
    }
}

impl Slot<Payer> {
    function phaseMin(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function phaseMax(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function ordered(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<Payer>) returns (word) {
        return 0;
    }
    function approves(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function doubleApproval(p: Proxy<Payer>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<Payer>) returns (word) {
        return 1;
    }
    function take<c>(p: Proxy<Payer>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        if (frameExists(ctx, at)) {
            if (!isCurrentFrame(ctx, at)) {
                if (verifyFrameAsks(ctx, at, 1)) {
                    return nextFrame(at);
                }
            }
        }
        return noMatch();
    }
}

impl Slot<Body> {
    function phaseMin(p: Proxy<Body>) returns (word) {
        return 2;
    }
    function phaseMax(p: Proxy<Body>) returns (word) {
        return 2;
    }
    function ordered(p: Proxy<Body>) returns (word) {
        return 1;
    }
    function thisCount(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function approves(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function doubleApproval(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function payBeforeExec(p: Proxy<Body>) returns (word) {
        return 0;
    }
    function take<c>(p: Proxy<Body>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        return skipModes(ctx, at, frameModeDefault(), frameModeSender());
    }
}

impl<a, b> Slot<Then<a, b>> where a: Slot, b: Slot {
    function phaseMin(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.phaseMin(@a);
    }
    function phaseMax(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.phaseMax(@b);
    }
    function ordered(p: Proxy<Then<a, b>>) returns (word) {
        if (Slot.ordered(@a) == 1) {
            if (Slot.ordered(@b) == 1) {
                if (Slot.phaseMax(@a) <= Slot.phaseMin(@b)) {
                    return 1;
                }
            }
        }
        return 0;
    }
    function thisCount(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.thisCount(@a) + Slot.thisCount(@b);
    }
    function approves(p: Proxy<Then<a, b>>) returns (word) {
        return Slot.approves(@a) | Slot.approves(@b);
    }
    function doubleApproval(p: Proxy<Then<a, b>>) returns (word) {
        if (Slot.doubleApproval(@a) == 1) {
            return 1;
        }
        if (Slot.doubleApproval(@b) == 1) {
            return 1;
        }
        if ((Slot.approves(@a) & Slot.approves(@b)) != 0) {
            return 1;
        }
        return 0;
    }
    function payBeforeExec(p: Proxy<Then<a, b>>) returns (word) {
        if (Slot.payBeforeExec(@a) == 1) {
            return 1;
        }
        if (Slot.payBeforeExec(@b) == 1) {
            if ((Slot.approves(@a) & 2) == 0) {
                return 1;
            }
        }
        return 0;
    }
    function take<c>(p: Proxy<Then<a, b>>, ctx: c, at: uint256) returns (uint256) where c: TxView {
        let m: uint256 = Slot.take(@a, ctx, at);
        if (m == noMatch()) {
            return noMatch();
        }
        return Slot.take(@b, ctx, m);
    }
}

// Small functions keep the frames of the Yul path shallow.

// Whether frame `at` is in the frame list.
function frameExists<c>(ctx: c, at: uint256) returns (bool) where c: TxView {
    return Typedef.rep(at) < Typedef.rep(TxView.frameCount(ctx));
}

// Whether frame `at` is the frame that is executing.
function isCurrentFrame<c>(ctx: c, at: uint256) returns (bool) where c: TxView {
    return Typedef.rep(at) == Typedef.rep(TxView.current(ctx));
}

// Whether frame `at`, which exists, targets the executing account.
function frameIsOwn<c>(ctx: c, at: uint256) returns (bool) where c: TxView {
    return TxView.frameTarget(ctx, at) == TxView.thisAddress(ctx);
}

// The position after frame `at`.
function nextFrame(at: uint256) returns (uint256) {
    return uint256(Typedef.rep(at) + 1);
}

// Whether frame `at`, which exists, is a VERIFY frame asked to approve `scope`.
function verifyFrameAsks<c>(ctx: c, at: uint256, scope: word) returns (bool) where c: TxView {
    if (TxView.frameMode(ctx, at) == frameModeVerify()) {
        return TxView.frameScope(ctx, at) == scope;
    }
    return false;
}

// Consumes frames from `at` while their mode is `a` or `b` (PROOF twice, or
// DEFAULT and SENDER). The test `at < frameCount` precedes each read, since
// FRAMEPARAM of a missing frame halts. Never fails.
function skipModes<c>(ctx: c, at: uint256, a: word, b: word) returns (uint256) where c: TxView {
    let j: uint256 = at;
    let go: bool = true;
    for (; go;) {
        go = false;
        if (frameExists(ctx, j)) {
            if (frameModeIs(ctx, j, a, b)) {
                j = nextFrame(j);
                go = true;
            }
        }
    }
    return j;
}

// Whether frame `at`, which exists, has mode `a` or `b`.
function frameModeIs<c>(ctx: c, at: uint256, a: word, b: word) returns (bool) where c: TxView {
    let m: word = TxView.frameMode(ctx, at);
    return m == a || m == b;
}

// The well-formedness rules of section "Shapes" (W1 to W5), in order. The first
// failure panics with its code: 0x5301 proof frames come first, then
// validation frames, then actions; 0x5302 the handler's own frame is named
// exactly once; 0x5303 a scope is approved twice; 0x5304 payment is approved
// before execution; 0x5305 the frames do not approve both execution and
// payment. In a `comptime` binding a panic stops compilation.
function shapeCheck(ordered: word, thisCount: word, approves: word, double: word, payFirst: word) returns (word) {
    let code: word = shapeViolation(ordered, thisCount, approves, double, payFirst);
    if (code != 0) {
        panic(code);
    }
    return 1;
}

// The code of the first rule broken, or 0.
function shapeViolation(ordered: word, thisCount: word, approves: word, double: word, payFirst: word) returns (word) {
    if (ordered == 0) {
        return 0x5301;
    }
    if (thisCount != 1) {
        return 0x5302;
    }
    if (double != 0) {
        return 0x5303;
    }
    if (payFirst != 0) {
        return 0x5304;
    }
    if (approves != 3) {
        return 0x5305;
    }
    return 0;
}

// 1 unless `violation` is `code`, which panics. In a `comptime` binding the
// panic stops compilation.
function shapeRule(violation: word, code: word) returns (word) {
    if (violation == code) {
        panic(code);
    }
    return 1;
}

impl<t> Shape<Whole<t>> where t: Slot {
    function wellFormed(p: Proxy<Whole<t>>) returns (word) {
        return shapeCheck(Slot.ordered(@t), Slot.thisCount(@t), Slot.approves(@t), Slot.doubleApproval(@t), Slot.payBeforeExec(@t));
    }
    function violation(p: Proxy<Whole<t>>) returns (word) {
        return shapeViolation(Slot.ordered(@t), Slot.thisCount(@t), Slot.approves(@t), Slot.doubleApproval(@t), Slot.payBeforeExec(@t));
    }
    function matches<c>(p: Proxy<Whole<t>>, ctx: c) returns (bool) where c: TxView {
        return Slot.take(@t, ctx, uint256(0)) == TxView.frameCount(ctx);
    }
}

impl<a, b> Shape<Either<a, b>> where a: Shape, b: Shape {
    function wellFormed(p: Proxy<Either<a, b>>) returns (word) {
        let x: word = Shape.wellFormed(@a);
        let y: word = Shape.wellFormed(@b);
        return x & y;
    }
    function violation(p: Proxy<Either<a, b>>) returns (word) {
        let x: word = Shape.violation(@a);
        if (x != 0) {
            return x;
        }
        return Shape.violation(@b);
    }
    function matches<c>(p: Proxy<Either<a, b>>, ctx: c) returns (bool) where c: TxView {
        if (Shape.matches(@a, ctx)) {
            return true;
        }
        return Shape.matches(@b, ctx);
    }
}

// The standard shapes. Each corresponds to a prefix the public mempool
// recognizes ("self_verify", "only_verify, pay"), preceded by any number of
// proof frames and followed by actions. These shapes consume the entire
// frame list and refuse transactions with EIP-7906 ASSERT frames.
type SelfPaid = Whole<Then<Proofs, Then<This<ExecPay>, Body>>>;
type Sponsored = Whole<Then<Proofs, Then<This<Exec>, Then<Payer, Body>>>>;
type SelfOrSponsored = Either<SelfPaid, Sponsored>;

// --- Entry through the dispatcher ---
//
// A public method takes a context as its leading parameter. The dispatcher
// makes the context (running the entry checks) when it decodes the arguments,
// and the context takes no calldata, so the method's ABI signature is that of
// its remaining parameters. The `entry-type` pragma tells the compiler that
// these types are not ABI values.
pragma entry-type Verify, SelfCall;

impl<s> ABIAttribs<Verify<s>> {
    function headSize(ty: Proxy<Verify<s>>) returns (word) {
        return 0;
    }
    function isStatic(ty: Proxy<Verify<s>>) returns (bool) {
        return true;
    }
}

impl ABIAttribs<SelfCall> {
    function headSize(ty: Proxy<SelfCall>) returns (word) {
        return 0;
    }
    function isStatic(ty: Proxy<SelfCall>) returns (bool) {
        return true;
    }
}

impl<s, reader> ABIDecode<ABIDecoder<Verify<s>, reader>, Verify<s>> where s: Shape, reader: WordReader {
    function decode(ptr: ABIDecoder<Verify<s>, reader>, currentHeadOffset: word) returns (Verify<s>) {
        return enterVerify(@s);
    }
}

impl<reader> ABIDecode<ABIDecoder<SelfCall, reader>, SelfCall> where reader: WordReader {
    function decode(ptr: ABIDecoder<SelfCall, reader>, currentHeadOffset: word) returns (SelfCall) {
        return enterSelf();
    }
}

impl<s> MethodArgsSig<Verify<s>> {
    function argsSig(p: Proxy<Verify<s>>) returns (string) {
        return "";
    }
}

impl<s, rest> MethodArgsSig<(Verify<s>, rest)> where rest: SigString {
    function argsSig(p: Proxy<(Verify<s>, rest)>) returns (string) {
        return SigString.sigStr(@rest);
    }
}

impl MethodArgsSig<SelfCall> {
    function argsSig(p: Proxy<SelfCall>) returns (string) {
        return "";
    }
}

impl<rest> MethodArgsSig<(SelfCall, rest)> where rest: SigString {
    function argsSig(p: Proxy<(SelfCall, rest)>) returns (string) {
        return SigString.sigStr(@rest);
    }
}

// The scope word of a VERIFY frame's context is the scope the frame was asked
// to approve.
impl<s> GrantContext<Verify<s>> {
    function requestedScope(a: Verify<s>) returns (word) {
        match (a) {
            case Verify(_, r) {
                return r;
            }
        }
    }
}

impl<s, rest> GrantContext<(Verify<s>, rest)> {
    function requestedScope(a: (Verify<s>, rest)) returns (word) {
        match (a) {
            case (v, _) {
                return GrantContext.requestedScope(v);
            }
        }
    }
}
