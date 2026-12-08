pragma solcore;

pragma entry-type Ctx;

enum Ctx {
    Ctx
}

contract Entry {
    function h(x: word, c: Ctx) public returns (word) {
        return x;
    }
}
