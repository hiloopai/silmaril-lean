module

public import Silmaril.SSA.BasePreservation.ObservedBlock.Defs
import Silmaril.Proofs.SSA.BasePreservation.ObservedBlock.Extract

/-! # Extracting a block across a fresh-only action

New proofs in Neel Krishnaswami’s original base calculus.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/observed-block.md`. -/

public section
namespace SSA.BasePreservation.ObservedBlock
open Ref Nom SSA.Std BaseStructure Standard Footprints Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy} {A : sig.Ty}
  {L : LTyR (model N) Γ l} {m : Mode} {ε : Fx}
  {R : Assn (model N) Γ} {H : Assn (model N) (A :: Γ)} {u : RTm (model N) (A :: Γ) l .reg}

/-- Open any typed observation at its actual witness and heap. Only the input heaps
must be supported by the environment. Keep the exact mode and grade. -/
theorem continuation (hr : Owned R)
    (d : Proven (.reg m L (.observe A H u) R ε)) :
    Proven (.reg m L.wk u (reached H R) ε) :=
  Proofs.continuation hr d

/-- The observation alone returns the witness without changing the heap.
Its footprint may vary, even at a fixed witness. -/
theorem relay (hf : ∀ γ, (H.fam γ).Functional) (h : R.Entails (H.star .top).ex) :
    Proven (.reg .tot (.arr A (reached H R) .one)
      (.observe A H (.app .stoup (.var .z))) R Fx.one) :=
  Proofs.relay hf h

/-- The receiver transports through both binders. -/
theorem receive_subst (f : SEOp) (v : Tm sig .pure Γ (sig.esrc f)) (H : Assn (model N) (A :: sig.etrg f :: Γ))
    (σ : Subst Γ Δ) :
    (receive f v H).subst σ = receive f (v.subst σ) (H.substS σ.lift.lift) :=
  Proofs.receive_subst f v H σ

variable {f : SEOp} {v : Tm sig .pure Γ (sig.esrc f)}
  {U : Assn (model N) (A :: sig.etrg f :: Γ)} {b : RTm (model N) (A :: Γ) l .reg}

/-- Move the block outside any of the five instructions. The block is arbitrary.
Keep the full judgment and derive the equation even if ordinary action congruence is unavailable. -/
theorem extract (hr : Owned R)
    (d : Proven (.reg m L ((receive f v U).ssubst (.lam b)) R ε)) :
    Proven (.reg m L (.slet (.lam b) (receive f v U)) R ε) ∧
      Proven (.eqReg L ((receive f v U).ssubst (.lam b)) (.slet (.lam b) (receive f v U)) R) :=
  Proofs.extract hr d

variable {p : Parameters.Code N Γ} {body : RTm (model N) (A :: Γ) (.arr p.A) .reg}

/-- At any substitution, the ordinary total typing at any grade suffices.
Check only the block, never the footprint of the preceding observation. -/
theorem equation (σ : Subst Γ Δ) (shape : p.c = (receive f v U).ssubst (.lam body))
    (h : ProtectedNames.Relayed true body ∨ AllocationKeys.Allocated p.P p.Q ∧ AllocationKeys.Check false body)
    (d : Proven (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) (p.P.substS σ) ε)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ shape h d

/-- Derive the original one-address producer equation. No restriction on the trial derivation. -/
theorem fresh (shape : p.c = (receive f v U).ssubst (.lam body))
    (h : ProtectedNames.Relayed true body ∨ AllocationKeys.Allocated p.P p.Q ∧ AllocationKeys.Check false body)
    (d : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) :=
  Proofs.fresh shape h d

/-- Specialize to uniformly isolated fresh cells. The block may inhale empty-heap addresses. -/
theorem isolated (shape : p.c = (receive f v U).ssubst (.lam body))
    (hidden : ∀ γ, (p.P.sat γ).Nonempty → IsolatedCell.Hidden p.Q γ)
    (h : AllocationKeys.Check false body) (d : Proven (ProtectedNames.trial p)) :
    Proven (ProducerTest.fresh p) :=
  fresh shape (.inr ⟨AllocationKeys.allocated hidden, h⟩) d

end SSA.BasePreservation.ObservedBlock
