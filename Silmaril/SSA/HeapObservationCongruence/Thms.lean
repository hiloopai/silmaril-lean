module

public import Silmaril.SSA.HeapObservationCongruence.Defs
import Silmaril.Proofs.SSA.HeapObservationCongruence.Producer

/-! # Staging observations through fresh allocation

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11 and S2.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapObservationCongruence
open Ref SSA.Std BaseStructure Standard BasePreservation Escape AllocationCongruence StagedObservation HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {r : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {ε : Fx} {m : Mode}

/-- Cross fresh allocations even with active read-only invariance and
effect transfer. Staging leaves existing labels and parallel nodes intact.
The region need not be a finite producer. -/
theorem staged (d : WithHeap (.reg m L r P ε)) :
    WithHeap (.reg m L (stage true r) P ε) ∧ WithHeap (.eqReg L r (stage true r) P) :=
  Proofs.staged d

/-! ## Unrestricted substitutions into a finite producer -/

variable {A : sig.Ty} {t : RTm (model N) Γ (.arr A) .reg} {U : LTyR (model N) Γ (.arr A)}
  {d n : ℕ} {p : Parameters.Code N Γ} {K : LTyR (model N) Γ (.arr p.A)}

/-- From any typing in the full heap table, compare the original with its
staged version at every substitution. The conclusion needs only the
separately typed allocation equation. It forgets the original exit. -/
theorem compare (σ : Subst Γ Δ) (path : Observed.Path A d n t) (h : WithHeap (.reg m U t P ε)) :
    WithAlloc (.eqReg (.arr A .top .one) (t.subst σ) (stage true (t.subst σ)) (P.substS σ)) :=
  Proofs.compare σ path h

/-- Type the producer at any exit. Check the requested output only on
actual unframed runs. No alias-safety or visibility test is needed. -/
theorem equation (σ : Subst Γ Δ) (path : Observed.Path p.A d n p.c) (h : WithHeap (.reg m K p.c p.P ε))
    (ok : LocalPost n p.c p.P (freshExit p.Q)) :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ path h ok

/-- One partial typing at the original fresh exit suffices. No typing
in the larger context, totality proof or effect guarantee is needed. -/
theorem of_typing (σ : Subst Γ Δ) (path : Observed.Path p.A d n p.c) {φ : Fx}
    (h : WithHeap (.reg m (.arr p.A (freshExit p.Q) φ) p.c p.P ε)) :
    WithAlloc (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  equation σ path h (Proofs.localPost h)

/-- The single-address comparison follows for isolated and visible outputs alike. -/
theorem fresh (path : Observed.Path p.A d n p.c) (h : WithHeap (ProtectedNames.trial p)) :
    WithAlloc (ProducerTest.fresh p) :=
  Proofs.fresh path h

/-- The two caller typings may use arbitrary labels, frames and exits.
Only the finite producer needs a semantic local postcondition. -/
theorem call (u : Parameters.Call p Δ) (path : Observed.Path p.A d n p.c)
    (ok : LocalPost n p.c p.P (freshExit p.Q)) {δ δ' : Fx}
    (a : WithHeap (u.site δ δ').left) (b : WithHeap (u.site δ δ').right) : WithHeap (u.site δ δ').equation :=
  Proofs.call u path ok a b

/-- Reapply an ordinary replacement under arbitrary substitution.
Only the two caller typings need to have been transported already. -/
theorem site (s : Site N) (σ : Subst s.Γ Δ) (path : Observed.Path s.A d n s.c)
    (h : WithHeap s.produce) (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) :=
  Proofs.site s σ path h a b

end SSA.HeapObservationCongruence
