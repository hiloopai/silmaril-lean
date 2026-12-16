module

public import Silmaril.SSA.BasePreservation.Escape.Test.Defs
import Silmaril.Proofs.SSA.BasePreservation.Escape.Test.Issue
import Silmaril.Proofs.SSA.BasePreservation.Escape.Test.Need

/-! S2 with a private result, read-only invariance and effect transfer.
New proofs for Neel Krishnaswami's *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.BasePreservation.Escape.Test

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

/-- The old location cannot be the result. No cell remains. -/
theorem exit_at (γ : (model N).env Γ) (x : N) (w : Heap N) :
    w ∈ (exit N).at γ x ↔ x ∉ supp γ ∧ w = emp :=
  Proofs.exit_at γ x w

/-- The two fresh-exit assertions differ after adding a location. -/
theorem collides (γ : (model N).env Γ) :
    Collision (returnedName N Γ) (Subst.ofRen (Ren.wk (A := Addr))) :=
  Proofs.collides γ

theorem total :
    Proven (.reg .tot (exit N) (issue N (Γ := Γ)) (Invariant.cell N) Fx.detNb) :=
  Proofs.total

/-- Even with a collision, the substituted producer can certify freshness
relative to the entire target context. -/
theorem target_total (σ : Subst (Addr :: Γ) Δ) :
    Proven (.reg .tot (exit N) ((issue N).subst σ) ((Invariant.cell N).substS σ) Fx.detNb) :=
  Proofs.target_total σ

theorem replacement : Proven (equation N (Γ := Γ)) :=
  Proofs.replacement

/-- Includes the original, restrictive exit in the comparison. -/
theorem replacement_subst (σ : Subst (Addr :: Γ) Δ) :
    Proven (subst (heapSubst N) (equation N) σ) :=
  Proofs.replacement_subst σ

theorem replacement_wk (A : sig.Ty) : Proven (wk A (equation N (Γ := Γ))) :=
  wk_subst (equation N) A ▸ replacement_subst (Subst.ofRen (Ren.wk (A := A)))

/-- Every typing at this exit needs read-only invariance. -/
theorem needs_invariance (γ : (model N).env (Addr :: Γ)) (m : Mode) (ε : Fx) :
    ¬ On (specs N) (HeapTypicality.effects N) NoInv
      (.reg m (exit N) (issue N (Γ := Γ)) (Invariant.cell N) ε) :=
  Proofs.needs_invariance γ m ε

/-- Even at permissive exits, nonblocking requires region effect transfer.
Label effect transfer, replacement and read-only invariance remain available. -/
theorem needs_transfer {Sg : Specs (model N)} {E : EffAlg (model N)} (γ : (model N).env (Addr :: Γ))
    {L : LTyR (model N) (Addr :: Γ) (.arr Addr)} (m : Mode) (ε : E.E (Addr :: Γ)) (hb : E.pred .nb ε) :
    ¬ On Sg E (· ≠ .eqEffectReg) (.reg m L (issue N (Γ := Γ)) (Invariant.cell N) ε) :=
  Proofs.needs_transfer γ m ε hb

end SSA.BasePreservation.Escape.Test
