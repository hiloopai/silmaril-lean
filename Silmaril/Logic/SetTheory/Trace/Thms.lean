module

public import Silmaril.Logic.SetTheory.Trace.Defs
public import Silmaril.Logic.SetTheory.Thms
import Silmaril.Proofs.Logic.SetTheory.Trace

@[expose] public section

/-!
# Semantics of bounded trace formulas

`reach R F k` means a run of exactly `k` steps of `R` ending in `F`, in every membership
structure (sound and complete). For the explicit successor relation `isSucc` in Lean's `ZFSet`,
the runs from `∅` are exactly the von Neumann numerals. Scoped ZFC soundness in `ZFSet` then
transfers derivations of trace sentences to actual runs, so a closed trace sentence that is false
in `ZFSet` is not provable.
-/

namespace Silmaril.Logic.SetTheory.Inductive.Trace

universe u v

open Formula

/-- Sound and complete: the `k`-step reach formula denotes a `k`-step run, in any structure. -/
theorem eval_reach {M : Type u} [Membership M M] {n : Nat} (R : Formula (n + 2))
    (F : Formula (n + 1)) (E : Fin n → M) (k : Nat) (x : M) :
    (reach R F k).eval (Fin.cons x E) ↔ Run (Step R E) (Holds F E) k x :=
  Proofs.eval_reach R F E k x

/-- The closed trace sentence holds exactly when some initial state has such a run. -/
theorem holds_sentence {M : Type u} [Membership M M] (I : Formula 1) (R : Formula 2)
    (F : Formula 1) (k : Nat) :
    Formula.holds (M := M) (sentence I R F k) ↔
      ∃ x : M, Holds I Fin.elim0 x ∧ Run (Step R Fin.elim0) (Holds F Fin.elim0) k x :=
  Proofs.holds_sentence I R F k

/-- In `ZFSet`, `isEmpty` denotes `∅`. -/
theorem holds_isEmpty {n : Nat} (E : Fin n → ZFSet.{v}) (x : ZFSet.{v}) :
    Holds (isEmpty (n := n)) E x ↔ x = ∅ :=
  Proofs.holds_isEmpty E x

/-- In `ZFSet`, `isSucc` denotes the von Neumann successor `x ↦ x ∪ {x}`. -/
theorem step_isSucc {n : Nat} (E : Fin n → ZFSet.{v}) (x y : ZFSet.{v}) :
    Step (isSucc (n := n)) E x y ↔ y = SetTheory.succ x :=
  Proofs.step_isSucc E x y

/-- Successor runs from `∅` of length `k` end exactly at the numeral `k`. -/
theorem run_succ_iff {n : Nat} (E : Fin n → ZFSet.{v}) (P : ZFSet.{v} → Prop) (k : Nat) :
    Run (Step (isSucc (n := n)) E) P k ∅ ↔ P (SetTheory.numeral k) :=
  Proofs.run_succ_iff E P k

/-- The closed successor-trace sentence is true in `ZFSet` iff its target holds of numeral `k`. -/
theorem holds_succSentence (F : Formula 1) (k : Nat) :
    Formula.holds (M := ZFSet.{v}) (succSentence F k) ↔ Holds F Fin.elim0 (SetTheory.numeral.{v} k) :=
  Proofs.holds_succSentence F k

/-- A scoped ZFC proof of a closed trace sentence yields an actual run in `ZFSet`. -/
theorem run_of_derivation {I F : Formula 1} {R : Formula 2} {k : Nat}
    (d : ZFC.Derivation [] (sentence I R F k)) :
    ∃ x : ZFSet.{0}, Holds I Fin.elim0 x ∧ Run (Step R Fin.elim0) (Holds F Fin.elim0) k x :=
  (holds_sentence I R F k).1 (Theorems.zfc_zfset_sound d Fin.elim0 (by simp))

/-- Scoped ZFC does not prove that `k + 1` successor steps from `∅` end at `∅`. -/
theorem not_derivable_succ_isEmpty (k : Nat) :
    ¬ Nonempty (ZFC.Derivation [] (succSentence isEmpty (k + 1))) := by
  rintro ⟨d⟩
  have h := (holds_succSentence.{0} isEmpty (k + 1)).1
    (Theorems.zfc_zfset_sound d Fin.elim0 (by simp))
  exact SetTheory.succ_ne_empty _ ((holds_isEmpty _ _).1 h)

end Silmaril.Logic.SetTheory.Inductive.Trace
