module

public import Silmaril.SSA.Refinement.Uniform.Loop.Thms
public import Silmaril.SSA.Refinement.Uniform.Observer.Defs
import Silmaril.Proofs.SSA.Refinement.Uniform.Comparison

/-!
# A separating observer for the outer uniformity rule

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

theorem suppInitial : supp (𝔸 := ℤ) initial = ∅ := Proofs.suppInitial

theorem startObserver : Start observer {0} Tbl.nil 0 initial none 0 := Proofs.startObserver

theorem fitsObserver (c : Code Unit) : Fits sem (start c) (observer.part 0) :=
  ⟨_, Proofs.startFit c⟩

/-- A single linked run can validate an unbounded history. -/
theorem linkedInfs :
    Infs machine sem observer {0} (start (Tree.dagger linked 0)) 0 :=
  Proofs.linkedInfs

/-- No run on the unit state can validate an unbounded history. -/
theorem rankedNoInfs :
    ¬ Infs machine sem observer {0} (start (Tree.dagger ranked ())) 0 :=
  Proofs.rankedNoInfs

/-- Any given finite prefix can be validated on either side. -/
theorem everyCheckpoint (n : ℕ) :
    Covers machine sem observer {0} (start (Tree.dagger linked 0)) 0 n ∧
      Covers machine sem observer {0} (start (Tree.dagger ranked ())) 0 n :=
  let h := Proofs.linkedCovers n
  ⟨h, (finiteAgreement (Finset.mem_singleton_self _) initialEntry).1.covers observer
    _ _ _ _ _ subset_rfl startObserver (fun _ => rfl) (fitsObserver _) n h⟩

end SSA.Refinement.Uniform
