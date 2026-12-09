pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// Gallery row 3: Payment is approved before execution. The shape is refused when the context is
// entered, at compile time.
type PayFirst = Whole<Then<Proofs, Then<Payer, Then<This<Exec>, Body>>>>;

contract Account {
    function validate(v: Verify<PayFirst>) public returns (Grant) {
        return grantAllIf(true);
    }
}
