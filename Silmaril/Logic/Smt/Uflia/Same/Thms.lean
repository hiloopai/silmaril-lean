module

public import Silmaril.Logic.Smt.Uflia.Same.Defs
import Silmaril.Proofs.Logic.Smt.Uflia.Same

/-! # Structural comparison: soundness

An accepted comparison certifies equal sorts and equal terms. Nothing is claimed for a
rejected comparison.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.Uflia

variable {U : Type} {A : Signature U}

/-- Uninterpreted symbols are never matched: only interpreted structure is compared. -/
def SymbolTest.none : SymbolTest A := ⟨fun _ _ => false, fun h => Bool.noConfusion h⟩

theorem allFin_eq_true {n : Nat} {f : Fin n → Bool} (h : allFin n f = true) (k : Fin n) :
    f k = true :=
  Proofs.allFin_eq_true h k

variable [DecidableEq U]

theorem Operation.same_sound {sym : SymbolTest A} {n inputs output n' inputs' output'}
    {op : Operation A n inputs output} {op' : Operation A n' inputs' output'}
    (h : Operation.same sym op op' = true) :
    n = n' ∧ inputs ≍ inputs' ∧ output = output' ∧ op ≍ op' :=
  Proofs.operation_same_sound h

theorem Term.same_sound {sym : SymbolTest A} {s t : SortCode U} {p : Term A s} {q : Term A t}
    (h : Term.same sym p q = true) : s = t ∧ p ≍ q :=
  Proofs.term_same_sound p h

theorem Term.eq_of_same {sym : SymbolTest A} {s : SortCode U} {p q : Term A s}
    (h : Term.same sym p q = true) : p = q :=
  eq_of_heq (Term.same_sound h).2

end Silmaril.Logic.Smt.Uflia
