module

public import Silmaril.SSA.BasePreservation.StagedObservation.Defs
import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Retain

/-! # Staging observations at the original base contracts

New S2 proofs for Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.StagedObservation
open Ref SSA.Std BaseStructure Standard Escape Parameters

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {i : sig.CTy}
  {r : RTm (model N) Γ l .reg} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {p : Code N Γ} {m : Mode} {ε : Fx} {b : Bool} {R : Rule → Prop}

/-- No free or bound witness is captured by the new label. -/
theorem stage_subst (b : Bool) (t : RTm (model N) Γ l i) (σ : Subst Γ Δ) :
    stage b (t.subst σ) = (stage b t).subst σ :=
  Proofs.reindex b t σ

/-- Stop at allocation. Keep the mode, refinement and full grade with no rule restriction. -/
theorem before_alloc (d : Proven (.reg m L r P ε)) :
    Proven (.reg m L (stage false r) P ε) ∧ Proven (.eqReg L r (stage false r) P) :=
  Proofs.applyStage (fun _ => rfl) (toOn d)

/-- Cross allocation if the proof uses only the ordinary action rule there. -/
theorem through_alloc (hn : ¬ R .opFresh) (d : On (specs N) (HeapTypicality.effects N) R (.reg m L r P ε)) :
    Proven (.reg m L (stage true r) P ε) ∧ Proven (.eqReg L r (stage true r) P) :=
  Proofs.applyStage (fun h => (hn h).elim) d

/-- Prove the unmodified equation at a substitution from one total typing at
the ordinary exit. The input grade can be arbitrary. -/
theorem equation (σ : Subst Γ Δ) (ok : R .opFresh → b = false) (hq : AllocationKeys.Allocated p.P p.Q)
    (h : AllocationKeys.Check false (stage b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R
      (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ok hq h d

/-- Derive the one-address comparison without identifying the private key on return. -/
theorem comparison (ok : R .opFresh → b = false) (hq : AllocationKeys.Allocated p.P p.Q)
    (h : AllocationKeys.Check false (stage b p.c))
    (d : On (specs N) (HeapTypicality.effects N) R (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  Proofs.comparison ok hq h d

/-- Unrestricted trial on the isolated branch. Only the code after staging is tested. -/
theorem isolated (hq : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ)
    (h : AllocationKeys.Check false (stage false p.c)) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  comparison (fun _ => rfl) (AllocationKeys.allocated hq) h (toOn d)

namespace Retain
variable (N) (k : ℕ)

/-- The ordinary trial of the two-allocation program needs no `opFresh` rule. -/
theorem trial : On (specs N) (HeapTypicality.effects N) (fun a => a ≠ .opFresh) (ProtectedNames.trial (code N k)) :=
  Proofs.Retain.trial N k

/-- Keep the original observation immediately before free in the conclusion. -/
theorem comparison : Proven (ProducerTest.fresh (code N k)) :=
  Proofs.Retain.comparison N k

end Retain

end SSA.BasePreservation.StagedObservation
