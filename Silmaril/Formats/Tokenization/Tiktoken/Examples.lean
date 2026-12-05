module

import Silmaril.Formats.Tokenization.Tiktoken.Defs
meta import Silmaril.Formats.Tokenization.Tiktoken.Defs

namespace Silmaril.Formats.Tokenization.Tiktoken

private def readText (text : String) : Except ReadError (Array Row) := read text.toUTF8

local instance : BEq (Except ReadError (Array Row)) where
  beq
    | .ok actual, .ok expected => actual == expected
    | .error actual, .error expected => actual == expected
    | _, _ => false

-- Synthetic rows exercise source order, sparse ranks and arbitrary payload bytes.
#guard readText "AA== 42\nYWJj 0\n/+4= 4294967295" ==
  .ok #[⟨[0], 42⟩, ⟨[97, 98, 99], 0⟩, ⟨[255, 238], 4294967295⟩]
#guard readText "AA== 42\n" == .ok #[⟨[0], 42⟩]
#guard readText "" == .ok #[]

#guard readText "AA== 0\n\n" == .error ⟨2, .invalidFields⟩
#guard readText "AA==  0" == .error ⟨1, .invalidFields⟩
#guard readText "AA==\t0" == .error ⟨1, .invalidFields⟩
#guard readText " 0" == .error ⟨1, .invalidFields⟩
#guard readText "AA== 0 extra" == .error ⟨1, .invalidFields⟩
#guard readText "AA== 0\r\n" == .error ⟨1, .invalidRank⟩
#guard read ⟨#[65, 65, 61, 61, 32, 48, 10, 0xff]⟩ == .error ⟨2, .invalidUtf8⟩

#guard readText "A!A== 0" == .error ⟨1, .invalidBase64⟩
#guard readText "AB== 0" == .error ⟨1, .invalidBase64⟩
#guard readText "AA 0" == .error ⟨1, .invalidBase64⟩
#guard readText "_-4= 0" == .error ⟨1, .invalidBase64⟩
#guard readText "==== 0" == .error ⟨1, .invalidBase64⟩

#guard readText "AA== +1" == .error ⟨1, .invalidRank⟩
#guard readText "AA== -1" == .error ⟨1, .invalidRank⟩
#guard readText "AA== 01" == .error ⟨1, .invalidRank⟩
#guard readText "AA== 1_0" == .error ⟨1, .invalidRank⟩
#guard readText "AA== ١" == .error ⟨1, .invalidRank⟩
#guard readText "AA== 4294967296" == .error ⟨1, .rankOutOfRange⟩
#guard readText "AA== 12345678901234567890" == .error ⟨1, .rankOutOfRange⟩

#guard readText "AA== 0\nAQ== 1\nAQ== 2" == .error ⟨3, .duplicateSpelling 2⟩
#guard readText "AA== 0\nAQ== 1\nAg== 0" == .error ⟨3, .duplicateRank 1⟩
#guard readText "AA== 0\nAA== 0" == .error ⟨2, .duplicateSpelling 1⟩

end Silmaril.Formats.Tokenization.Tiktoken
