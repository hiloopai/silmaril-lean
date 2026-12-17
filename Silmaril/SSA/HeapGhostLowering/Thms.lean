module

public import Silmaril.SSA.HeapGhostLowering.Defs
import Silmaril.Proofs.SSA.HeapGhostLowering.Example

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
total mode or any of the three flags, even through equation transfer. -/
theorem Blockable.flags (ok : Blockable Q) (d : WithHeap (.reg m L (.inhale A Q r) P ε))
    {γ : (model N).env Γ} (h : (P.sat γ).Nonempty) : m = .part ∧ ¬ ε.ro ∧ ¬ ε.det ∧ ¬ ε.nb :=
  Proofs.flags ok d h

/-- Invert a standalone unit acquisition without restricting the proof rules. -/
theorem Blockable.peel (ok : Blockable (U.wk (A := .unit)))
    (d : WithHeap (.reg m L (.inhale .unit U.wk t.wk) P ε)) :
    WithHeap (.reg m L t (U.star P) Fx.none) :=
  Proofs.peel ok d

/-! ## Reductions under region and label binders -/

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

/-! ## Exact replacement and S2 -/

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
theorem failure (d : WithHeap j) (A : sig.Ty) (bad : ¬ WithHeap (wk A j)) :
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

/-! ## Beyond exact input -/

section Inputs
open Silmaril.SSA.SpawnLaws (NoInhale)

variable {B : sig.Ty} {Q : Assn (model N) (A :: Addr :: Γ)}
  {c v : RTm (model N) Γ (.arr A) .reg}

/-- Construct a total nonblocking implementation fresh for the whole
caller after eliminating inhales. Bound input names by the original
parameters. Neither exact input nor
`NoChoice` is needed. Compare the programs at the old exit. -/
theorem strong (σ : Subst Γ Δ) {U : Assn (model N) Δ}
    (names : ∀ δ heap, heap ∈ U.sat δ → Nom.supp (𝔸 := N) heap ⊆ Nom.supp ((model N).substEnv σ δ))
    (z : Lowers c v) (h : NoInhale v)
    (d : WithHeap (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) U ε)) :
    WithHeap (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
      (relay true (v.subst σ)) U Fx.nbOnly) ∧
    WithHeap (.eqReg (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (relay true (v.subst σ)) U) :=
  Proofs.strong σ names z h d

/-- Compare on a possibly infinite union of exact input slices.
Give a total typing at the substituted exit that still counts the
selector among the source parameters. The selector can carry names. -/
theorem indexed (σ : Subst Γ Δ) {H : Assn (model N) (B :: Γ)}
    (cover : H.ex = P) (each : HeapTypicality.Exact H)
    (precise : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate) (hq : NoChoice Q)
    (z : Lowers c v) (h : NoInhale v)
    (d : WithHeap (.reg .tot (.arr A ((freshExit (Q.ren (Ren.wk (A := B)).lift.lift)).substS σ.lift.lift) .one)
      (c.subst σ).wk (H.substS σ.lift) ε)) :
    WithHeap (.eqReg (.arr A .top .one) (c.subst σ)
      (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) (P.substS σ)) :=
  Proofs.indexed σ cover each precise hq z h d

/-- One checked typing before substitution suffices for every caller.
The exhale on the union must be determinate, and the post must satisfy
the original `NoChoice` condition. No selector survives in the equation. -/
theorem indexed_substitute (σ : Subst Γ Δ) {H : Assn (model N) (B :: Γ)}
    (cover : H.ex = P) (each : HeapTypicality.Exact H)
    (precise : ∀ γ, ((P.wk (A := .unit)).fam γ).Determinate) (hq : NoChoice Q)
    (z : Lowers c v) (h : NoInhale v)
    (d : Checked (.reg .tot (.arr A (freshExit (Q.ren (Ren.wk (A := B)).lift.lift)) .one) c.wk H ε)) :
    WithHeap (.eqReg (.arr A .top .one) (c.subst σ)
      (RTm.specTm (P.substS σ) (Q.substS σ.lift.lift)) (P.substS σ)) :=
  Proofs.indexed_substitute σ cover each precise hq z h d

end Inputs

/-! ## Havoc before recursive choice -/

namespace Example

variable (N : Type) [DecidableEq N] [Infinite N]

/-- Refill with an arbitrary word, then immediately free that address. -/
theorem reduction : Lowers (program N) (body N) := Proofs.reduction N

/-- The isolated cell in the post need not be visible. -/
theorem eligible : Eligible (code N) :=
  Eligible.of_noInhale (reduction N) (Proofs.plain N)

/-- The earlier relay test rejects the program even on the exact slice. -/
theorem rejected : ¬ Ready (code N) (relay true (program N)) :=
  Proofs.rejected N

/-- The entire input includes different heaps in the same environment. -/
theorem not_exact : ¬ HeapTypicality.Exact (input N) :=
  Proofs.not_exact N

/-- The acquired word can point outside the local environment. -/
theorem unconfined : ¬ Footprints.Known (((input N).wk (A := .unit)).wk (A := .unit)) :=
  Proofs.unconfined N

/-- On the whole input the program is total and nonblocking at
the caller-fresh exit, for any substitution. -/
theorem typed (σ : Subst [Addr] Δ) :
    WithHeap (.reg .tot (.arr .unit (freshExit ((code N).Q.substS σ.lift.lift)) .one)
      ((program N).subst σ) ((input N).substS σ) Fx.nbOnly) :=
  Proofs.typed N σ

/-- On all stored words, including pointers, derive the equation
of the original program and the specification with the whole input. -/
theorem comparison (σ : Subst [Addr] Δ) :
    WithHeap (.eqReg (.arr .unit .top .one) ((program N).subst σ)
      (RTm.specTm ((input N).substS σ) ((code N).Q.substS σ.lift.lift)) ((input N).substS σ)) :=
  Proofs.comparison N σ

/-- Recover the usual exact-slice equation with the original ghost syntax. -/
theorem exact_comparison (σ : Subst [Addr] Δ) :
    WithHeap (subst (heapSubst N) (ProducerTest.equation (code N)) σ) :=
  equation σ (eligible N) (Proofs.sliceTyping N σ)

end Example
end SSA.HeapGhostLowering
