module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Tokens
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Source

/-! # Located i32 aliases in the Full Wax parser

Token completeness is unconditional. The source theorems isolate longest-match
rule selection (`Winners`); they prove decoding, identifier validation, locations,
lexer iteration, field accumulation and lowering. No relocation or external fuel.
These are sufficient conditions, not a characterization of the full language.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.Alias

variable {cs : List Char} {ts : List LToken} {fs : Module Loc}

theorem Source.tokens {i : Nat} (g : Source i cs ts fs) : Tokens ts fs :=
  Proofs.Wasm.Wax.Full.Parse.Alias.tokens g

theorem parseTokens_eq {a : Array LToken} (g : Tokens a.toList fs) : parseTokens a = .ok fs :=
  Proofs.Wasm.Wax.Full.Parse.Alias.parseTokens_eq g

/-- An isolated declaration missing its terminator fails at EOF, for any name and spans. -/
theorem missing_semi (a b c d e : Loc) (x : String) :
    parseTokens #[⟨.type_, a⟩, ⟨.ident x, b⟩, ⟨.equal, c⟩, ⟨.ident "i32", d⟩, ⟨.eof, e⟩] =
      .error ⟨e, "Expecting ';'."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.Alias.missing_semi a b c d e x

theorem lex_of_winners {b : ByteArray} (g : Source 0 cs ts fs)
    (hb : b.data.toList = cs.map (fun c => c.toNat.toUInt8)) (hw : Winners cs.toArray 0 ts) :
    lex b = .ok ts.toArray :=
  Proofs.Wasm.Wax.Full.Parse.Alias.lex_eq g hb hw

theorem parseBytes_of_winners {b : ByteArray} (g : Source 0 cs ts fs)
    (hb : b.data.toList = cs.map (fun c => c.toNat.toUInt8)) (hw : Winners cs.toArray 0 ts) :
    parseBytes b = .ok fs := by
  simp only [parseBytes, lex_of_winners g hb hw]
  exact parseTokens_eq (by simpa using g.tokens)

theorem parseString_of_winners {s : String} (g : Source 0 s.toList ts fs)
    (hw : Winners s.toList.toArray 0 ts) : parseString s = .ok fs :=
  parseBytes_of_winners g (by simpa using Proofs.Wasm.Wax.Full.Parse.Alias.bytes g) hw

end Silmaril.Wasm.Wax.Full.Parse.Alias
