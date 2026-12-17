module

public import Silmaril.SSA.HeapGhostLowering.Defs
import Silmaril.Proofs.SSA.HeapGhostLowering.Contexts

/-! # Ghost acquisitions and weakening in the standard heap

Independent proofs for **Neel Krishnaswami**'s *ssa-v2*, base §§4.7–4.11,
S2 and S7. See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.HeapGhostLowering
open Ref SSA.Std BasePreservation AllocationCongruence

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {P U : Assn (model N) Γ} {Q : Assn (model N) (A :: Γ)}
  {r : RTm (model N) (A :: Γ) l .reg} {t : RTm (model N) Γ l .reg} {m : Mode} {ε : Fx}

/-- A compatible frame can block all offers exactly when every offered
heap owns a key from the environment. Its stored values and the reply
may involve other names. The empty family passes vacuously. -/
theorem blockable_iff : Blockable Q ↔ ∀ γ a p, p ∈ Q.sat (γ, a) → ¬ Disjoint p.dom (Nom.supp γ) :=
  Proofs.blockable_iff

/-- At each enabled input, a total or flagged standalone inhale admits
an offer avoiding any finite set of keys. The reply may vary with the set. -/
theorem offers (d : WithHeap (.reg m L (.inhale A Q r) P ε))
    (f : m = .tot ∨ ε.ro ∨ ε.det ∨ ε.nb) {γ : (model N).env Γ} (h : (P.sat γ).Nonempty) (D : Finset N) :
    ∃ a p, p ∈ Q.sat (γ, a) ∧ Disjoint p.dom D :=
  Proofs.offers d f h D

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

open BaseStructure Standard Escape ObservationRelay

variable {p : Parameters.Code N Γ} {R : Assn (model N) Δ} {j : Site.J N}

/-- No test of the returned witness is needed after eliminating inhales. -/
theorem Eligible.of_noInhale {c : RTm (model N) Γ (.arr p.A) .reg}
    (z : Lowers p.c c) (h : Silmaril.SSA.SpawnLaws.NoInhale c) : Eligible p :=
  ⟨c, z, .inl (relayed_of_noInhale h)⟩

/-- On any subdomain, a total old-exit typing at any grade suffices
if lowering eliminates the inhales. Neither compared term changes. -/
theorem compare (σ : Subst Γ Δ) (sub : R.Entails (p.P.substS σ)) {v : RTm (model N) Γ (.arr p.A) .reg}
    (z : Lowers p.c v) (h : Silmaril.SSA.SpawnLaws.NoInhale v)
    (d : WithHeap (.reg .tot (.arr p.A ((freshExit p.Q).substS σ.lift) .one) (p.c.subst σ) R ε)) :
    WithHeap (.eqReg (.arr p.A .top .one) (p.c.subst σ)
      (RTm.specTm (p.P.substS σ) (p.Q.substS σ.lift.lift)) R) :=
  Proofs.compare σ sub z h d

/-- Compare a transported producer at a permissive exit. This also
allows residual confined inhales with no isolated output on enabled inputs. -/
theorem equation (σ : Subst Γ Δ) (ok : Eligible p)
    (d : WithHeap (subst (heapSubst N) p.typing σ)) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  Proofs.equation σ ok d

/-- Solve the single-address trial without any assumption on aliased inputs. -/
theorem fresh (ok : Eligible p) (d : WithHeap (ProtectedNames.trial p)) :
    WithHeap (ProducerTest.fresh p) :=
  Proofs.fresh ok d

/-- Recover the original replacement equation at the actual caller.
The frame, continuation and their grades are unrestricted. -/
theorem site (s : Site N) (σ : Subst s.Γ Δ)
    (ok : Eligible (ProducerTest.code s) ∨ ¬ Collision s.Q σ)
    (c : WithHeap (subst (heapSubst N) s.produce σ))
    (a : WithHeap (subst (heapSubst N) s.left σ))
    (b : WithHeap (subst (heapSubst N) s.right σ)) : WithHeap (subst (heapSubst N) s.equation σ) :=
  Proofs.site s σ ok c a b

/-- Any S2 failure forces a replacement with three transportable typings
and a collision. Every permitted lowering of the producer fails the relay test. -/
theorem failure {j : Site.J N} (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
    ∃ (s : Site N) (Θ : Ctx sig) (σ : Subst s.Γ Θ),
      (∀ {Ξ} (τ : Subst s.Γ Ξ), WithHeap (subst (heapSubst N) s.produce τ) ∧
        WithHeap (subst (heapSubst N) s.left τ) ∧ WithHeap (subst (heapSubst N) s.right τ)) ∧
      WithHeap s.equation ∧ ¬ WithHeap (subst (heapSubst N) s.equation σ) ∧ Collision s.Q σ ∧
      ¬ Eligible (ProducerTest.code s) :=
  Proofs.failure d A bad

/-- Every earlier HeapWeakening certificate is accepted without any reductions. -/
theorem Checked.previous (d : HeapWeakening.Checked j) : Checked j := Proofs.previous d

/-- Read the restricted derivation as one in the original full heap table. -/
theorem Checked.der (d : Checked j) : WithHeap j := Proofs.derive d

/-- Simultaneous value substitution for all four judgment shapes. -/
theorem Checked.substitute (d : Checked j) (σ : Subst (ctx j) Δ) : WithHeap (subst (heapSubst N) j σ) :=
  Proofs.substitute d σ

/-- Base weakening by any value sort. -/
theorem Checked.weaken (d : Checked j) (B : sig.Ty) : WithHeap (wk B j) :=
  wk_subst j B ▸ d.substitute (Subst.ofRen (Ren.wk (A := B)))

end SSA.HeapGhostLowering
