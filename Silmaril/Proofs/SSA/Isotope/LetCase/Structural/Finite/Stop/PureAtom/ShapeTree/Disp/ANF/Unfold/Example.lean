module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Unfold
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect.Thms

/-! # Proofs for loops that run a bounded number of times -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.LoopExample.LoopProofs

open LetIter.LocallyNameless (HasType Equiv Pure Derivation)
open EffectExample (EOp oneAtom nest12 nest21)
open LetIter.Semantics.Categorical.Syntactic (RepairedLocallySmallValidity)

abbrev B : Ty Unit := .base ()
abbrev G0 : Ctx Empty (Ty Unit) := .nil

variable {f g : EOp}

theorem opT {m : Nat} {Γ : BoundCtx (Ty Unit) m} {a : LetIter.LocallyNameless.Tm Empty EOp m}
    (hf : f = .k1 ∨ f = .k2) (ha : HasType EOp G0 Γ a B) : HasType EOp G0 Γ (.op f a) B := by
  rcases hf with rfl | rfl <;> exact .op ha

/-- The body read under one more binder, for the outer case payload. -/
def body₂ (f g : EOp) : LetIter.LocallyNameless.Tm Empty EOp 3 :=
  .case (.bv 0) (.inr (.inr .unit)) (.inl (.op f (.op g (.bv 3))))

theorem exitT : HasType EOp G0 (oneAtom.snoc B) (.bv 0) B := .bv

section Typing

variable (hf : f = .k1 ∨ f = .k2) (hg : g = .k1 ∨ g = .k2)
include hf hg

theorem body_typed : HasType EOp G0 (oneAtom.snoc S) (body f g) (.coprod B S) :=
  .case .bv (.inr (.inr .unit)) (.inl (opT hf (opT hg .bv)))

theorem body₂_typed : HasType EOp G0 ((oneAtom.snoc S).snoc S) (body₂ f g) (.coprod B S) :=
  .case .bv (.inr (.inr .unit)) (.inl (opT hf (opT hg .bv)))

theorem rT : HasType EOp G0 (oneAtom.snoc .unit) (.inl (.op f (.op g (.bv 1)))) (.coprod B S) :=
  .inl (opT hf (opT hg (.bv (ι := 1))))

theorem iterT : HasType EOp G0 (oneAtom.snoc S) (.iter (.bv 0) (body₂ f g)) B := .iter .bv (body₂_typed hf hg)

/-- One unfolding at a known pure state. -/
theorem step (v : LetIter.LocallyNameless.Tm Empty EOp 1) (hv : HasType EOp G0 oneAtom v S)
    (pv : Pure (false : Bool) v) :
    Equiv (false : Bool) G0 oneAtom (.iter v (body f g))
      (.case (.case v (.inr (.inr .unit)) (.inl (.op f (.op g (.bv 1))))) (.bv 0) (.iter (.bv 0) (body₂ f g))) B :=
  (Equiv.fixpoint hv (body_typed hf hg)).trans
    (Equiv.letBeta pv hv (.case (body_typed hf hg) .bv (.iter .bv (body_typed hf hg).underBinder.underBinder)))

/-- From state `inr ()`: exit with `f(g(x))`. -/
theorem last : Equiv (false : Bool) G0 oneAtom (.iter (.inr .unit) (body f g)) (.op f (.op g (.bv 0))) B := by
  have hx : HasType EOp G0 oneAtom (.op f (.op g (.bv 0))) B := opT hf (opT hg .bv)
  have s₂ : Equiv (false : Bool) G0 oneAtom
      (.case (.inr .unit) (.inr (.inr .unit)) (.inl (.op f (.op g (.bv 1))))) (.inl (.op f (.op g (.bv 0))))
        (.coprod B S) :=
    (Equiv.caseBetaR (A := Ty.unit) .unit (.inr (.inr .unit)) (rT hf hg)).trans
      (Equiv.letBeta .unit .unit (rT hf hg))
  have c₂ : Equiv (false : Bool) G0 oneAtom
      (.case (.inl (.op f (.op g (.bv 0)))) (.bv 0) (.iter (.bv 0) (body₂ f g))) (.op f (.op g (.bv 0))) B :=
    (Equiv.caseBetaL (B := S) hx exitT (iterT hf hg)).trans (Equiv.letEta hx)
  exact (step hf hg _ (.inr .unit) (.inr .unit)).trans
    ((Equiv.case s₂ (.refl exitT) (.refl (iterT hf hg))).trans c₂)

/-- **Certificate**: two unfoldings by the native fixpoint law. -/
theorem cert : Equiv (false : Bool) G0 oneAtom (loop f g) (.op f (.op g (.bv 0))) B := by
  have s₁ : Equiv (false : Bool) G0 oneAtom
      (.case (.inl .unit) (.inr (.inr .unit)) (.inl (.op f (.op g (.bv 1))))) (.inr (.inr .unit)) (.coprod B S) :=
    (Equiv.caseBetaL (B := Ty.unit) .unit (.inr (.inr .unit)) (rT hf hg)).trans
      (Equiv.letBeta .unit .unit (.inr (.inr .unit)))
  have c₁ : Equiv (false : Bool) G0 oneAtom
      (.case (.inr (.inr .unit)) (.bv 0) (.iter (.bv 0) (body₂ f g))) (.iter (.inr .unit) (body f g)) B :=
    (Equiv.caseBetaR (A := B) (.inr .unit : HasType EOp G0 oneAtom (.inr .unit) S) exitT (iterT hf hg)).trans
      (Equiv.letBeta (.inr .unit) (.inr .unit) (iterT hf hg))
  exact (step hf hg _ (.inl .unit) (.inl .unit)).trans
    ((Equiv.case s₁ (.refl exitT) (.refl (iterT hf hg))).trans (c₁.trans (last hf hg)))

theorem certOnce : Equiv (false : Bool) G0 oneAtom (loopOnce f g) (.op f (.op g (.bv 0))) B := last hf hg

end Typing

theorem pureInhabited : PureInhabited (α := Unit) (Φ := EOp) false := by
  intro f hf
  cases f with
  | s => exact ⟨.inl .unit⟩
  | k1 => exact absurd hf (fun h => by cases h)
  | k2 => exact absurd hf (fun h => by cases h)

/-- The bounded loop iterating twice is valid against the one iterating once. -/
theorem twice_once_valid (d₁ : Derivation EOp G0 oneAtom (loop .k1 .k2) B)
    (d₂ : Derivation EOp G0 oneAtom (loopOnce .k1 .k2) B) : RepairedLocallySmallValidity false d₁ d₂ := by
  let dn : LocallyNameless.Derivation EOp Reply.Γ₀ oneAtom nest12 B := .op (.op .bv)
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ _ M _ coh shared pure
  exact (ANFProofs.unfold_validAt_iff pureInhabited d₁ d₂ dn dn (cert (.inl rfl) (.inr rfl))
    (certOnce (.inl rfl) (.inr rfl))).2 (LocallyNameless.Refinement.refl dn.toHasType) J M coh shared pure

/-- Loops exiting with the two request orders are not valid. -/
theorem orders_separate (d₁ : Derivation EOp G0 oneAtom (loop .k1 .k2) B)
    (d₂ : Derivation EOp G0 oneAtom (loop .k2 .k1) B) : ¬ RepairedLocallySmallValidity false d₁ d₂ := by
  intro h
  let dn₁ : LocallyNameless.Derivation EOp Reply.Γ₀ oneAtom nest12 B := .op (.op .bv)
  let dn₂ : LocallyNameless.Derivation EOp Reply.Γ₀ oneAtom nest21 B := .op (.op .bv)
  exact EffectExample.order_separates_native ((ANFProofs.unfold_validAt_iff pureInhabited d₁ d₂ dn₁ dn₂
    (cert (.inl rfl) (.inr rfl)) (cert (.inr rfl) (.inl rfl))).mp h)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.LoopExample.LoopProofs
