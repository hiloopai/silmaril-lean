module

public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords

/-! # Longest-match selection for the words and equals sign of an i32 alias

`drop` describes the real suffix at any cursor. Selection is on the original
array with arbitrary text after the indicated follower. These are local rule
and width results, not yet a whole-source completeness theorem.
-/

public section

namespace Silmaril.Wasm.Wax.Full.LexInt.Steps.AliasWords

variable {cs : Array Char} {i : Nat} {post : List Char} {c : Char}

/-- The keyword wins the tie with the identifier rule. -/
theorem type_rule (h : cs.toList.drop i = "type".toList ++ ' ' :: post) :
    Lex.best cs i = some (.fixed "type" .type_, 4) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords.type_rule h

theorem name_rule {x : List Char} (hne : x ≠ [])
    (upper : ∀ d ∈ x, 'A' ≤ d ∧ d ≤ 'Z') (h : cs.toList.drop i = x ++ c :: post)
    (hc : c = ' ' ∨ c = '=') : Lex.best cs i = some (.ident, x.length) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords.name_rule hne upper h hc

theorem equal_rule (h : cs.toList.drop i = '=' :: c :: post)
    (hc : c = ' ' ∨ c = 'i') : Lex.best cs i = some (.fixed "=" .equal, 1) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords.equal_rule h hc

/-- `i32` is an identifier, not a fixed keyword. -/
theorem i32_rule (h : cs.toList.drop i = "i32".toList ++ c :: post)
    (hc : c = ' ' ∨ c = ';') : Lex.best cs i = some (.ident, 3) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.AliasWords.i32_rule h hc

end Silmaril.Wasm.Wax.Full.LexInt.Steps.AliasWords
