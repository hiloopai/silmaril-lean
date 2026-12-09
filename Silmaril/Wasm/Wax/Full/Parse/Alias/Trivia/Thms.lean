module

public import Silmaril.Wasm.Wax.Full.Parse.Alias.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Alias.Trivia

/-! # Empty modules in the Full Wax alias grammar

Unconditional source completeness for `[ ;]*` only. The suffix lemmas work
in the original array, so `winners_semi` can also precede a declaration.
The `Source.decl` case of `Source → Winners` remains open.
-/

public section

namespace Silmaril.Wasm.Wax.Full.Parse.Alias.Trivia

variable {a : Array Char} {i w : Nat} {cs : List Char} {ts : List LToken}

/-- The gap obligation in `Winners`, also usable before declaration terminals. -/
theorem gap (hi : i ≤ a.size) (h : a.toList.drop i = spaces w ++ cs)
    (hs : cs.head? ≠ some ' ') (ht : cs.head? ≠ some '\t') (hw : i < i+w) :
    Lex.best a i = some (.white, i+w-i) :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Trivia.gap hi h hs ht hw

theorem winners_eof (hi : i ≤ a.size) (h : a.toList.drop i = spaces w) :
    Winners a i [⟨.eof, ⟨i+w, i+w⟩⟩] :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Trivia.winners_eof hi h

theorem winners_semi (hi : i ≤ a.size) (h : a.toList.drop i = spaces w ++ ';' :: cs) :
    Winners a i (⟨.semi, ⟨i+w, i+w+1⟩⟩ :: ts) ↔ Winners a (i+w+1) ts :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Trivia.winners_semi hi h

/-- An empty field list rules out the declaration constructor. -/
theorem winners_empty (g : Source i cs ts []) (hi : i ≤ a.size)
    (h : a.toList.drop i = cs) : Winners a i ts :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Trivia.winners_empty g hi h

theorem parseString_empty {s : String} (h : ∀ c ∈ s.toList, c = ' ' ∨ c = ';') :
    parseString s = .ok [] :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Trivia.parseString_empty h

theorem parseBytes_empty {b : ByteArray} (h : ∀ v ∈ b.data.toList, v = 32 ∨ v = 59) :
    parseBytes b = .ok [] :=
  Proofs.Wasm.Wax.Full.Parse.Alias.Trivia.parseBytes_empty h

end Silmaril.Wasm.Wax.Full.Parse.Alias.Trivia
