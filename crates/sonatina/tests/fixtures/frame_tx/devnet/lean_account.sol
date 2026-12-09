pragma solcore;

import * from std;
import * from std.dispatch;
import { frameparam, revert_ } from std.opcodes;
import {
    currentFrameIndex,
    frameParamAllowedScope,
    frameParamMode,
    frameModeVerify,
    leanSphincsVerifier,
    txSigHash,
    hasClaim,
    approveFrame
} from std.eip8141;

contract LeanAccount {
    key: bytes32;

    constructor(initialKey: bytes32) payable {
        key = initialKey;
    }

    fallback() payable {
        if (msgSender() == address(0xaa)) {
            let current = Typedef.rep(currentFrameIndex());
            if (frameparam(current, frameParamMode()) == frameModeVerify()) {
                if (!hasClaim(leanSphincsVerifier(), key, txSigHash())) {
                    revert_(0, 0);
                }
                approveFrame(uint256(frameparam(current, frameParamAllowedScope())));
            }
        }
    }
}
