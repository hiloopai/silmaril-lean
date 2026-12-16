module

public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Replay

/-! Type the staged producer at the fresh exit. Return to the original
producer by transitivity at a permissive exit. -/

public section
namespace SSA.BasePreservation.StagedObservation.Proofs
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {p : Code N Γ}
  {b : Bool} {R : Rule → Prop}

theorem comparison (ok : R .opFresh → b = false) (hq : AllocationKeys.Allocated p.P p.Q)
    (h : AllocationKeys.Check false (stage b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) := by
  let v := { p with c := stage b p.c }
  obtain ⟨a, e⟩ := applyStage ok d
  rw [weaken] at a e
  have k := AllocationKeys.edited (p := v) (.same _) hq h a
  exact .transReg (.narrowEq e (.arr (fun _ _ _ => trivial) (Fx.le_refl _))) k

theorem equation (σ : Subst Γ Δ) (ok : R .opFresh → b = false) (hq : AllocationKeys.Allocated p.P p.Q)
    (h : AllocationKeys.Check false (stage b p.c)) {ε : Fx}
    (d : On (specs N) (HeapTypicality.effects N) R
      (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  obtain ⟨a, e⟩ := applyStage ok d
  rw [reindex] at a e
  have t := AllocationKeys.retype σ (Footprints.Owned.of_exact p.exactPre) hq (h.subst σ) a
  exact ProducerTest.alternative σ (ε := Fx.nbOnly) trivial t e

end SSA.BasePreservation.StagedObservation.Proofs
