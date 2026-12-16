module

public import Silmaril.SSA.Refinement.NoFault.Examples.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Examples

/-! An independent strictness witness for the domain change in
**Neel Krishnaswami**'s *ssa-v2*, `notes/concurrent/refinement.md` §4.11.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.NoFault.Examples

open Pool Pool.LocalOutcomes Nom SepAlg Machine.DetCounter Observations.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

variable {D : Finset ℕ} {Sp : Finset ℕ → Set (Part ℕ World PUnit)}
  {Post : Finset ℕ → Set (PUnit × Part ℕ World PUnit)}

/-- Every admissible run excludes local faults. -/
theorem domain : Domain (mach ℕ) sem Sp D twoReturns owned :=
  Proofs.domain

/-- Neither frozen safety relation accepts the fork, for any posts. -/
theorem not_safe :
    ¬ (mach ℕ).SafeD sem Post Sp D twoReturns owned ∧
    ¬ (mach ℕ).SafeDRev sem Post Sp D twoReturns owned :=
  Proofs.not_safe

/-- In two steps the fresh child has an outbox result. The start is named and fits. -/
theorem child_result :
    Start idle {0, 1} Tbl.nil 0 owned none PUnit.unit ∧
    Fits sem (Cfg.one Tbl.nil 0 twoReturns owned none) (idle.part PUnit.unit) ∧
    ∃ B τ, (sys (mach ℕ) sem idle).SReach
      ({0, 1}, Cfg.one Tbl.nil 0 twoReturns owned none, .unit) (B, τ, .unit) ∧
      τ.out.val 2 = some (PUnit.unit, emp) :=
  Proofs.child_result

/-- Even the universal return post forbids the result of another id. -/
theorem not_returns : ¬ Outbox.Returns (mach ℕ) sem Post (fun _ => ∅) ∅ twoReturns owned :=
  Proofs.not_returns

/-- The joint dead test removes a four-clause comparison. Even at revised-safe trees,
absence of autonomous divergence and deadlock is not downward closed for four clauses. -/
theorem blocked :
    LeRev (mach ℕ) sem ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned ∧
    ¬ NoFault.LeS (mach ℕ) sem (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned ∧
    RunTotal (mach ℕ) sem Set.univ (fun _ => ∅) ∅ (Tree.ret PUnit.unit) owned ∧
    ¬ RunTotal (mach ℕ) sem {idle} (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) owned :=
  Proofs.blocked

/-- The removed comparison also holds on the original safety domain. -/
theorem blocked_original :
    Pool.LeS (mach ℕ) sem (fun _ => ∅) ∅ (wait (Tree.ret PUnit.unit)) (Tree.ret PUnit.unit) owned :=
  Proofs.blocked_original

/-- The proposed order admits a self-comparison rejected by both frozen orders. -/
theorem added :
    NoFault.LeS (mach ℕ) sem Sp D twoReturns twoReturns owned ∧
    ¬ Pool.LeS (mach ℕ) sem Sp D twoReturns twoReturns owned ∧
    ¬ LeSRev (mach ℕ) sem Sp D twoReturns twoReturns owned :=
  ⟨On.refl domain, fun h => not_safe.1 h.safe, fun h => not_safe.2 h.safe⟩

/-- The proposed order still identifies the fresh temporary lock with return. -/
theorem temporary_equiv :
    NoFault.EquivS (mach ℕ) sem (fun _ => ∅) ∅ temporary (Tree.ret PUnit.unit) owned :=
  ⟨of_observations Observations.Examples.temporary_equiv.1,
    of_observations Observations.Examples.temporary_equiv.2⟩

/-- The detached stop deposits the owned part, outside the singleton stop post. -/
theorem stop_run :
    let o := some PUnit.unit
    let σ : Config := Cfg.one Tbl.nil 0 deposit owned o
    Start idle {0, 1} Tbl.nil 0 owned o .unit ∧ StopOk anyPart (fun _ => {emp}) o ∧
    Fits anyPart σ (idle.part .unit) ∧
    ∃ K τ, (sys (mach ℕ) anyPart idle).step ({0, 1}, σ, .unit) (K, τ, .unit) ∧
      τ.rest = owned ∧ τ.rest ≠ emp ∧ τ.out.val 0 = none :=
  Proofs.stop_run

/-- With fixed posts, even domain membership and no returns together
do not imply the stop bound. -/
theorem stop_gap :
    Domain (mach ℕ) anyPart (fun _ => {emp}) ∅ deposit owned ∧
      Outbox.Returns (mach ℕ) anyPart (fun _ => ∅) (fun _ => {emp}) ∅ deposit owned ∧
      ¬ Stops (mach ℕ) anyPart (fun _ => {emp}) ∅ deposit owned :=
  Proofs.stop_gap

end SSA.Refinement.NoFault.Examples
