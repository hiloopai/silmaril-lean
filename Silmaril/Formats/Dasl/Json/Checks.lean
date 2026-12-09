module

import Silmaril.Formats.Dasl.Json.Thms

namespace Silmaril.Formats.Dasl.Json

example : scalarToken? "null" = some .null := rfl
example : lookup .null [] = some .null := rfl
example : lookup .null [.key "null"] = none := rfl
example : lookup (.list 1 fun _ => .null) [.index 0] = some .null := rfl
example : lookup (.list 1 fun _ => .null) [.index 1] = none := rfl

example : scalarToken? "\"\\uD83D\\uDE00\"" = some (.string "😀") := rfl
example : keyToken? "\"😀\"" = some "😀" := rfl
example : keyToken? "\"\\uD800\"" = none := rfl
example : scalarToken? "\"\\uDC00\"" = none := rfl
example : scalarToken? " true" = none := rfl
example : scalarToken? "01" = none := rfl
example : scalarToken? "1." = none := rfl
example : scalarToken? "NaN" = none := rfl

example : scalarToken? "0" = some (.i64 0) := rfl
example : scalarToken? "-9223372036854775808" = some (.i64 0x8000000000000000) := rfl
example : scalarToken? "9223372036854775807" = some (.i64 0x7fffffffffffffff) := rfl
example : scalarToken? "9223372036854775808" = some (.bytes "9223372036854775808".toUTF8) := rfl
example : scalarToken? "-0" = some (.bytes "-0".toUTF8) := rfl
example : scalarToken? "1.0" = some (.bytes "1.0".toUTF8) := rfl
example : scalarToken? "1E+003" = some (.bytes "1E+003".toUTF8) := rfl

end Silmaril.Formats.Dasl.Json
