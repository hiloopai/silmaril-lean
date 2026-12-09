module

public import Silmaril.Wasm.Wax.Full.Lex.Defs
import Silmaril.Proofs.Wasm.Wax.Full.LexInt.Steps.Boundary

/-! # Full Wax longest-match boundaries

These conditions refer to the original character array, not lexer success or
an artificial sentinel. They apply at any prefix, independently of parsing.
-/

public section

namespace Silmaril.Wasm.Wax.Full.LexInt.Steps

variable {cs : Array Char} {i : Nat}

theorem end_rule (h : i = cs.size) : Lex.best cs i = some (.eof, 0) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.end_rule h

/-- No right context is required, even at the last scalar. -/
theorem semi_rule (h : cs[i]? = some ';') : Lex.best cs i = some (.fixed ";" .semi, 1) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.semi_rule h

/-- A nonempty U+0020 run ends at EOF or before a scalar other than space or tab. -/
theorem spaces_rule {pre post : List Char} {n : Nat} (hn : 0 < n)
    (h : cs.toList = pre ++ List.replicate n ' ' ++ post)
    (hs : post.head? ≠ some ' ') (ht : post.head? ≠ some '\t') :
    Lex.best cs pre.length = some (.white, n) :=
  Proofs.Wasm.Wax.Full.LexInt.Steps.spaces_rule hn h hs ht

end Silmaril.Wasm.Wax.Full.LexInt.Steps
