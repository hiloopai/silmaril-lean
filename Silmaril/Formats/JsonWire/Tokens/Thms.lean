module

public import Silmaril.Formats.JsonWire.Tokens.Defs
public import Silmaril.Formats.JsonWire.Defs
import Silmaril.Proofs.Formats.JsonWire.Tokens.Reader

public section

namespace Silmaril.Formats.JsonWire.Tokens

/-- The suffix may contain arbitrary tokens, including JSON5-only payloads. -/
theorem parsePrefix?_eq_some_iff (ts : List Token) (v : Ast) (r : List Token) :
    parsePrefix? ts = some (v, r) ↔ ts = print v ++ r :=
  Proofs.Formats.JsonWire.Tokens.parsePrefix?_eq_some_iff ts v r

/-- Both round trips on payload-bearing tokens, including all punctuation. -/
theorem parse?_eq_some_iff (ts : List Token) (v : Ast) :
    parse? ts = some v ↔ ts = print v :=
  Proofs.Formats.JsonWire.Tokens.parse?_eq_some_iff ts v

/-- Equality of results on all bytes, including rejection. -/
theorem parse_lex (bytes : Bytes) : (lex? bytes).bind parse? = JsonWire.parse? bytes :=
  Proofs.Formats.JsonWire.Tokens.parse_lex bytes

end Silmaril.Formats.JsonWire.Tokens
