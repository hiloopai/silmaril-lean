module

import Silmaril.Formats.JsonWire.Tokens.Thms
meta import Silmaril.Formats.JsonWire.Tokens.Defs

namespace Silmaril.Formats.JsonWire.Tokens

example (v : Ast) : parsePrefix? (print v ++ [.number .nan]) = some (v, [.number .nan]) :=
  (parsePrefix?_eq_some_iff _ _ _).2 rfl

-- Lexical and structural rejection are observable separately.
#guard (lex? ⟨"[1,]".toUTF8⟩).isSome
#guard ((lex? ⟨"[1,]".toUTF8⟩).bind parse?).isNone
#guard (lex? ⟨"1e+".toUTF8⟩).isNone
#guard (lex? (Bytes.ofList [34, 255, 34])).isNone
#guard (parse? [.identifier (stringUnits "true") true]).isNone
#guard (parse? [.null, .bool true]).isNone
#guard match lex? ⟨"{\"k\":[-0.00,\"\\uD800\"]}".toUTF8⟩ with
  | some [.objectOpen, .string key, .colon, .arrayOpen, .number (.finite d),
          .comma, .string s, .arrayClose, .objectClose] =>
    key == [107] && d == ⟨true, 0, -2⟩ && s == [0xD800]
  | _ => false

end Silmaril.Formats.JsonWire.Tokens
