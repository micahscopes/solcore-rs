pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A context declared without a value. The language accepts an uninitialized
// `let`; the value is then not made by `enterVerify`.
function forged(pk: SphincsKey) returns (bool) {
    let v: Verify<SelfPaid>;
    return proves(v, @LeanSphincs, pk, Msg.SigHash);
}

function useSelf(s: SelfCall) returns (bool) {
    return true;
}

function defaultSelf() returns (bool) {
    let s: SelfCall;
    return useSelf(s);
}
