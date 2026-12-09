pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;

pragma entry-type Ctx;

enum Ctx {
    Ctx
}

impl ABIAttribs<Ctx> {
    function headSize(ty: Proxy<Ctx>) returns (word) {
        return 0;
    }
    function isStatic(ty: Proxy<Ctx>) returns (bool) {
        return true;
    }
}

impl<reader> ABIDecode<ABIDecoder<Ctx, reader>, Ctx> where reader: WordReader {
    function decode(ptr: ABIDecoder<Ctx, reader>, currentHeadOffset: word) returns (Ctx) {
        return Ctx;
    }
}

impl SigString<Ctx> {
    function sigStr(p: Proxy<Ctx>) returns (string) {
        return "";
    }
}

// The scope that a handler's arguments say was requested: any word.
impl GrantContext<Ctx> {
    function requestedScope(a: Ctx) returns (word) {
        return 3;
    }
}

contract C {
    function validate(c: Ctx) public returns (Grant) {
        return grantBoth();
    }
}
