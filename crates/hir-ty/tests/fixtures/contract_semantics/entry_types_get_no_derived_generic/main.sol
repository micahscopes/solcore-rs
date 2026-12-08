pragma solcore;

pragma no-patterson-condition;
pragma no-bounded-variable-condition;
pragma entry-type Ctx;

trait Generic<a, rep> {}

enum Ctx {
    Ctx(word)
}

impl Generic<Ctx, word> {}
