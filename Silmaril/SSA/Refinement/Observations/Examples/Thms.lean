module

public import Silmaril.SSA.Refinement.Observations.Examples.Defs
import Silmaril.Proofs.SSA.Refinement.Observations.Blocked
import Silmaril.Proofs.SSA.Refinement.Observations.Obstruction
import Silmaril.Proofs.SSA.Refinement.Observations.Temporary

/-!
# Testing open-pool refinement in Neel Krishnaswami's token machine

Independent results for *ssa-v2*, `notes/concurrent/refinement.md`
§§4.1–4.2 and 4.5(ii). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Observations.Examples

open Pool Nom Machine.DetCounter

variable {d f : Program} {D : Finset ℕ}

/-- The singleton empty-resource interpretation respects permutations. -/
theorem sem_equivariant (π : FinPerm ℕ) (φ : PUnit) (r : Part ℕ World PUnit)
    (h : r ∈ sem φ) : π • r ∈ sem (π • φ) :=
  Proofs.sem_equivariant π φ r h

/-- With four clauses a blocked take is below every safe tree at the held part. -/
theorem wait_le (hd : Supports (↑D : Set ℕ) d) (hs : SafeRetRev (mach ℕ) sem D f owned) :
    LeRev (mach ℕ) sem D (wait d) f owned :=
  Proofs.wait_le hd hs

/-- An actual positive observation at a named, fitting start. -/
theorem wait_dead : Start idle {0, 1} Tbl.nil 0 owned none PUnit.unit ∧
    Fits sem (Cfg.one Tbl.nil 0 (wait d) owned none) (idle.part PUnit.unit) ∧
    At (mach ℕ) sem dead idle {0, 1} (Cfg.one Tbl.nil 0 (wait d) owned none) .unit .unit :=
  ⟨Proofs.test_start, Proofs.test_fit, Proofs.wait_dead⟩

/-- The four-clause direction is strict. Adding the dead test removes it. -/
theorem strict :
    LeRev (mach ℕ) sem ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned ∧
    ¬ LeRev (mach ℕ) sem ∅ (Tree.ret PUnit.unit) (wait (Tree.ret PUnit.unit)) owned ∧
    ¬ Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned :=
  Proofs.strict

/-- With either test, no singleton observer can distinguish these continuations. -/
theorem wait_order (hd : Supports (↑D : Set ℕ) d) (hf : Supports (↑D : Set ℕ) f) :
    Order (mach ℕ) sem {dead, outTest} (fun _ => ∅) D (wait d) (wait f) owned :=
  Proofs.wait_order hd hf

/-- Even a separating family of dead-state tests can fail P3.
The finished sibling has no resources but makes the outbox nonempty. -/
theorem obstruction :
    Separates {dead, outTest} ∧ ¬ Factors {dead, outTest} ∧
    Order (mach ℕ) sem {dead, outTest} (fun _ => ∅) ∅ (wait ⊥) (wait (Tree.ret PUnit.unit)) owned ∧
    Known idle {0, 1} (withResult (wait ⊥)) PUnit.unit ∧
    GoodRev (mach ℕ) sem {0, 1} (withResult (wait ⊥)) (idle.part PUnit.unit) ∧
    (withResult (wait ⊥)).pool.val 0 = some (wait ⊥, owned) ∧
    ¬ PoolOrder (mach ℕ) sem {dead, outTest} idle {0, 1} (withResult (wait ⊥))
      ((withResult (wait ⊥)).setThr 0 (wait (Tree.ret PUnit.unit)) owned) .unit :=
  Proofs.obstruction

/-- A private fresh lock can be created and destroyed before return in the extended order. -/
theorem temporary_equiv :
    Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ temporary (Tree.ret PUnit.unit) owned ∧
    Order (mach ℕ) sem {dead} (fun _ => ∅) ∅ (Tree.ret PUnit.unit) temporary owned :=
  Proofs.temporary_equiv

/-- The temporary lock is gone from the table, but its name is still known at the end. -/
theorem temporary_fresh :
    ∃ B ℓ, ℓ ∉ ({0, 1} : Finset ℕ) ∧ ℓ ∈ B ∧ (sys (mach ℕ) sem idle).SReach
      ({0, 1}, Cfg.one Tbl.nil 0 temporary owned none, .unit)
      (B, Cfg.oneRet Tbl.nil 0 PUnit.unit owned none, .unit) :=
  Proofs.temporary_fresh

end SSA.Refinement.Observations.Examples
