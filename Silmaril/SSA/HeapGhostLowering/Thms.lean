module

public import Silmaril.SSA.HeapGhostLowering.Defs
import Silmaril.Proofs.SSA.HeapGhostLowering.Replay

/-! # Ghost acquisitions and weakening in the standard heap

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11,
S2 and S7. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapGhostLowering
open Ref SSA.Std BasePreservation AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {P U : Assn (model N) Γ} {Q : Assn (model N) (A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg} {t : RTm (model N) Γ l .reg} {m : Mode} {ε : Fx}

/-- A key common to all offers suffices. It can depend on the environment. -/
theorem Blockable.of_key (key : ∀ γ, ∃ k, ∀ a p, p ∈ Q.sat (γ, a) → k ∈ p.dom) :
    Blockable Q :=
  Proofs.of_key key

/-- No inhabited standalone acquisition of a blockable resource admits
total mode or any of the three grades, even through equation transfer. -/
theorem Blockable.flags (ok : Blockable Q) (d : WithHeap (.reg m L (.inhale A Q r) P ε))
    {γ : (model N).env Γ} (h : (P.sat γ).Nonempty) : m = .part ∧ ¬ ε.ro ∧ ¬ ε.det ∧ ¬ ε.nb :=
  Proofs.flags ok d h

/-- Invert a standalone unit acquisition without restricting the proof rules. -/
theorem Blockable.peel (ok : Blockable (U.wk (A := .unit)))
    (d : WithHeap (.reg m L (.inhale .unit U.wk t.wk) P ε)) :
    WithHeap (.reg m L t (U.star P) Fx.none) :=
  Proofs.peel ok d

/-- Change a region in place. No precondition uniqueness, exit
restriction, side typing, or restriction on inference rules. -/
theorem region {u : RTm (model N) Γ l .reg} (z : Lowers t u) (d : WithHeap (.reg m L t P ε)) :
    WithHeap (.reg m L u P ε) ∧ WithHeap (.eqReg L t u P) :=
  Proofs.region z d

/-- Change the regions inside a label and keep its entire entry record.
Recursive labels, variant hiding, meet and effect transfer are included. -/
theorem label {k : sig.LTy} {x y : RTm (model N) Γ l (.lab k)} {M : LTyR (model N) Γ k}
    (z : Lowers x y) (d : WithHeap (.lab m L x M)) :
    WithHeap (.lab m L y M) ∧ WithHeap (.eqLab L x y M) :=
  Proofs.label z d

variable {Δ : Ctx sig} {i : sig.CTy} {u v : RTm (model N) Γ l i}

/-- Leave a whole label or region unchanged in a pass. -/
theorem Pass.refl (u : RTm (model N) Γ l i) : Pass u u := Proofs.reflexive u

/-- Keep the same selection of reductions after simultaneous substitution. -/
theorem Pass.subst (z : Pass u v) (σ : Subst Γ Δ) : Pass (u.subst σ) (v.subst σ) :=
  Proofs.passSubst z σ

/-- Weaken a pass under a value binder. -/
theorem Pass.wk (z : Pass u v) (A : sig.Ty) : Pass (u.wk (A := A)) v.wk :=
  Proofs.passWk z A

/-- No support or injectivity condition is required on the substitution. -/
theorem Lowers.subst (z : Lowers u v) (σ : Subst Γ Δ) : Lowers (u.subst σ) (v.subst σ) :=
  Proofs.lowersSubst z σ

end SSA.HeapGhostLowering
