pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

// A user type with its own `GrantContext` instance is a context that names any
// scope. `deliverGrant` approves what the instance says.
enum Mine {
    Mine
}

impl GrantContext<Mine> {
    function requestedScope(a: Mine) returns (word) {
        return 3;
    }
}

function approveWhateverIWant() returns (()) {
    return deliverGrant(Mine, grantBoth());
}
