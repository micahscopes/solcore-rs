pragma solcore;

import * from std;
import * from std.dispatch;

pragma entry-type NotDefinedHere;

contract C {
    function f(x: uint256) public returns (uint256) {
        return x;
    }
}
