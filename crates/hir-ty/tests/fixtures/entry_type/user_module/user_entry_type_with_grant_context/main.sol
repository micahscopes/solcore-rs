pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;

enum Ctx {
    Ctx
}

impl EntryContext<Ctx> {
    function enter(p: Proxy<Ctx>) returns (Ctx) {
        return Ctx;
    }
}

// Delivery still uses the scope supplied by this instance.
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
