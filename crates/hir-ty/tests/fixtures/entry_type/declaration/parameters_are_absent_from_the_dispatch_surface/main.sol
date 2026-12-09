pragma solcore;

pragma entry-type Ctx;

enum Ctx {
    Ctx
}

contract Entry {
    function f(c: Ctx, x: word) public returns (word) {
        return x;
    }
}
