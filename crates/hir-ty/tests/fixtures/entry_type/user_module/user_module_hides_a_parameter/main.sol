pragma solcore;

import * from std;
import * from std.dispatch;

pragma entry-type Hidden;

enum Hidden {
    Hidden(word)
}

impl ABIAttribs<Hidden> {
    function headSize(ty: Proxy<Hidden>) returns (word) {
        return 32;
    }
    function isStatic(ty: Proxy<Hidden>) returns (bool) {
        return true;
    }
}

impl<reader> ABIDecode<ABIDecoder<Hidden, reader>, Hidden> where reader: WordReader {
    function decode(ptr: ABIDecoder<Hidden, reader>, currentHeadOffset: word) returns (Hidden) {
        return Hidden(WordReader.read(WordReader.advance(ptr, currentHeadOffset)));
    }
}

impl SigString<Hidden> {
    function sigStr(p: Proxy<Hidden>) returns (string) {
        return "uint256";
    }
}

contract C {
    function f(h: Hidden, x: uint256) public returns (uint256) {
        return x;
    }
}
