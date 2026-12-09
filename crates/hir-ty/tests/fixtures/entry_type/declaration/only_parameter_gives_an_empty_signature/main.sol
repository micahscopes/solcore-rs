pragma solcore;

pragma entry-type Ctx;

enum Ctx {
    Ctx
}

contract Entry {
    function g(c: Ctx) public returns (word) {
        return 1;
    }
}
