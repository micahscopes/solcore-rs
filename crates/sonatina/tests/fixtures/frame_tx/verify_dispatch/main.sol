pragma solcore;

import * from std;
import * from std.dispatch;
import { Grant, grantBoth } from std.delivery;
import { Verify, SelfPaid } from std.frame;

contract VerifyDispatch {
    // #[() -> revert(0x4c826f1c)]
    function validate(v: Verify<SelfPaid>) public returns (Grant) {
        return grantBoth();
    }
}
