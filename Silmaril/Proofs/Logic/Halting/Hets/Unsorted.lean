module

public import Silmaril.Logic.Halting.Hets.Unsorted.Defs

@[expose] public section

namespace Silmaril.Proofs.Logic.Halting.Hets.Unsorted

open Silmaril.Logic.Institution.Examples
open Silmaril.Logic.Halting.Hets.Unsorted

variable {P : Type}

theorem satisfaction (M : UFOL.Structure (signature P)) (φ : PL.Formula P) :
    (sentence φ).Holds M ↔ φ.eval (valuation M) := by
  induction φ with
  | var p =>
    change M.rel (n := 0) (⟨rfl⟩, p) _ ↔ M.rel (n := 0) (⟨rfl⟩, p) _
    exact Iff.of_eq (congrArg (M.rel _) (funext fun j => j.elim0))
  | bot => exact ⟨fun h => h trivial, False.elim⟩
  | imp p q hp hq =>
    change ¬((sentence p).Holds M ∧ ¬(sentence q).Holds M) ↔ _
    rw [hp, hq]
    exact ⟨fun h hp => Classical.byContradiction fun hq => h ⟨hp, hq⟩,
      fun h hbad => hbad.2 (h hbad.1)⟩
  | and p q hp hq => exact and_congr hp hq
  | or p q hp hq =>
    change ¬(¬(sentence p).Holds M ∧ ¬(sentence q).Holds M) ↔ _
    rw [hp, hq]
    exact ⟨fun h => Classical.byContradiction fun neither =>
      h ⟨fun hp => neither (Or.inl hp), fun hq => neither (Or.inr hq)⟩,
      fun h hbad => h.elim hbad.1 hbad.2⟩

end Silmaril.Proofs.Logic.Halting.Hets.Unsorted
