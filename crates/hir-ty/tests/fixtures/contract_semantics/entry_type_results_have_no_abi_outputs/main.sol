pragma solcore;

pragma entry-type Ctx;

enum Ctx {
    Ctx
}

contract Entry {
    function k() public returns (Ctx) {
        return Ctx.Ctx;
    }
}
