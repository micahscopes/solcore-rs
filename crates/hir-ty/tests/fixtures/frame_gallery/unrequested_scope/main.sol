pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// `deliverGrant` takes the context, not a scope word.
function approveThree() returns (()) {
    return deliverGrant(3, grantBoth());
}
