// Account (a): one post-quantum key. The dispatcher supplies `v` only in a
// VERIFY frame whose transaction matches SelfOrSponsored, and the Grant leaves
// the frame by APPROVE of exactly the requested scope. `rotate` runs only when
// the account calls itself. A call with empty call data is a plain transfer of
// ether: the payable fallback accepts any value, changes nothing and returns
// nothing. Call data of one to three bytes and unknown selectors reach the same
// fallback and are refused as for a contract without one. Needs the Sonatina
// backend with --evm-version bogota, or the Yul backend through solc with
// verbatim.
pragma solcore;

import * from std;
import * from std.dispatch;
import * from std.delivery;
import * from std.frame;

function ownerSigned<c>(tx: c, pk: SphincsKey) returns (bool) where c: TxView {
    return proves(tx, @LeanSphincs, pk, Msg.SigHash);
}

contract PqWallet {
    pk: bytes32;

    constructor(key: bytes32) {
        pk = key;
    }

    function validate(v: Verify<SelfOrSponsored>) public returns (Grant) {
        return grantAllIf(ownerSigned(v, SphincsKey(pk)));
    }

    function rotate(s: SelfCall, key: bytes32) public returns (()) {
        pk = key;
    }

    // Core Solidity has no receive handler yet (std/dispatch.sol), so the fallback
    // is payable and refuses what a non-payable fallback would refuse: any other
    // call data first checks for value, then reverts as the default fallback does.
    fallback() payable {
        let size;
        assembly {
            size := calldatasize()
        }
        if (size != 0) {
            MethodLevelCallvalueCheck.checkCallvalue(@NonPayable);
            fallback_default_implementation();
        }
    }
}
