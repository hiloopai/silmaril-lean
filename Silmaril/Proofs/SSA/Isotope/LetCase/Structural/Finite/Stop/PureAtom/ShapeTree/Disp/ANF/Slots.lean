module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Slots.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Roots
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Effect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Truth

/-! # Proofs for requests over compound input slots -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SlotsExample.SlotsProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open EffectExample (EOp)
open EffectExample.ExampleProofs (pureSum)

/-- **Completeness over a product, an atom and a nested sum.** -/
theorem complete (d₁ : Derivation EOp Γ₀ slots split12 (.base ()))
    (d₂ : Derivation EOp Γ₀ slots split21 (.base ())) :
    AbortEquiv (false : Bool) Γ₀ slots split12 split21 (.base ()) ↔ ValidAt false d₁ d₂ :=
  ANFProofs.eff_iff_ctx (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) d₁ d₂ ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩

/-- Completeness at an `empty` input slot (no shapes). -/
theorem complete_empty (d₁ : Derivation EOp Γ₀ emptySlot nest12e (.base ()))
    (d₂ : Derivation EOp Γ₀ emptySlot nest21e (.base ())) :
    AbortEquiv (false : Bool) Γ₀ emptySlot nest12e nest21e (.base ()) ↔ ValidAt false d₁ d₂ :=
  ANFProofs.eff_iff_ctx (ShapeTreeProofs.pureInhabited_of_pureSum pureSum) d₁ d₂ trivial trivial

/-- Under an `empty` input the two orders are equivalent: the slot has no
shape to compare at. -/
theorem empty_equiv : AbortEquiv (false : Bool) Γ₀ emptySlot nest12e nest21e (.base ()) :=
  MixedProofs.shape_ext_at .empty (.op (.op .bv)) (.op (.op .bv)) (fun s => nomatch s)

theorem empty_valid (d₁ : Derivation EOp Γ₀ emptySlot nest12e (.base ()))
    (d₂ : Derivation EOp Γ₀ emptySlot nest21e (.base ())) : ValidAt false d₁ d₂ :=
  (complete_empty d₁ d₂).mp empty_equiv

section Sep

/-- Read `w` as `inl ()`, `x` as the remaining atom and `p` as `(x, x)`. -/
@[expose] def σ : Fin 3 → Tm Empty EOp 1 :=
  Fin.cases (.inl .unit) (Fin.cases (.bv 0) (fun _ => .pair (.bv 0) (.bv 0)))

theorem σ_subst : LocallyNameless.PureTypedSubst (false : Bool) Γ₀ slots EffectExample.oneAtom σ where
  typed i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i
    · exact .inl .unit
    · exact .bv
    · obtain rfl : l = 0 := Fin.fin_one_eq_zero l
      exact .pair .bv .bv
  pure i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · exact .inl .unit
    · exact .bv
    · exact .pair .bv .bv

theorem op_typed {n : Nat} {Γ : BoundCtx (Ty Unit) n} {a : Tm Empty EOp n} (f : EOp)
    (hf : f = .k1 ∨ f = .k2) (ha : HasType EOp Γ₀ Γ a (.base ())) :
    HasType EOp Γ₀ Γ (.op f a) (.base ()) := by
  rcases hf with rfl | rfl <;> exact .op ha

/-- At `w = inl ()` and `p = (x, x)`, `split f g` is natively `f(g(x))`. -/
theorem reduce (f g : EOp) (hf : f = .k1 ∨ f = .k2) (hg : g = .k1 ∨ g = .k2) :
    Equiv (false : Bool) Γ₀ EffectExample.oneAtom ((split f g).bsubst σ) (.op f (.op g (.bv 0))) (.base ()) := by
  have tf : ∀ {n : Nat} {Γ : BoundCtx (Ty Unit) n} {a : Tm Empty EOp n},
      HasType EOp Γ₀ Γ a (.base ()) → HasType EOp Γ₀ Γ (.op f (.op g a)) (.base ()) :=
    fun ha => op_typed f hf (op_typed g hg ha)
  have hR : HasType EOp Γ₀ (((EffectExample.oneAtom.snoc (.base ())).snoc (.base ())).snoc
      (.coprod .unit (.base ())))
      (.case (.bv 0) (.op f (.op g (.bv 4))) (.op f (.op g (.bv 0)))) (.base ()) :=
    .case .bv (tf .bv) (tf .bv)
  have hC : HasType EOp Γ₀ ((EffectExample.oneAtom.snoc (.base ())).snoc (.base ()))
      (.case (.inl .unit) (.op f (.op g (.bv 1)))
        (.case (.bv 0) (.op f (.op g (.bv 4))) (.op f (.op g (.bv 0))))) (.base ()) :=
    .case (.inl .unit : HasType EOp Γ₀ _ _ W) (tf .bv) hR
  have hR' : HasType EOp Γ₀ ((EffectExample.oneAtom.snoc (.base ())).snoc (.coprod .unit (.base ())))
      (.case (.bv 0) (.op f (.op g (.bv 3))) (.op f (.op g (.bv 0)))) (.base ()) :=
    .case .bv (tf .bv) (tf .bv)
  have inner : Equiv (false : Bool) Γ₀ (EffectExample.oneAtom.snoc (.base ()))
      (.let₁ (.bv 1) (.case (.inl .unit) (.op f (.op g (.bv 1)))
        (.case (.bv 0) (.op f (.op g (.bv 4))) (.op f (.op g (.bv 0))))))
      (.op f (.op g (.bv 1))) (.base ()) :=
    (Equiv.letBeta .bv .bv hC).trans ((Equiv.caseBetaL (B := .coprod .unit (.base ())) .unit
      (tf .bv) hR').trans (Equiv.letBeta .unit .unit (tf .bv)))
  exact (Equiv.pairBeta .bv .bv hC).trans ((Equiv.let₁ (.refl .bv) inner).trans
    (Equiv.letBeta .bv .bv (tf .bv)))

/-- **The orders separate over compound slots**: substituting `w = inl ()`,
`p = (x, x)` reduces both terms to `k1(k2(x))` and `k2(k1(x))`. -/
theorem order_separates_native : ¬ AbortEquiv (false : Bool) Γ₀ slots split12 split21 (.base ()) := by
  intro h
  have hs := Bool.BoolProofs.abortEquiv_bsubst h σ_subst
  exact EffectExample.ExampleProofs.order_separates_native
    ((LocallyNameless.Refinement.equiv (reduce .k1 .k2 (.inl rfl) (.inr rfl)).symm).trans
      (hs.trans (LocallyNameless.Refinement.equiv (reduce .k2 .k1 (.inr rfl) (.inl rfl)))))

theorem order_separates (d₁ : Derivation EOp Γ₀ slots split12 (.base ()))
    (d₂ : Derivation EOp Γ₀ slots split21 (.base ())) : ¬ ValidAt false d₁ d₂ :=
  fun h => order_separates_native ((complete d₁ d₂).mpr h)

end Sep

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SlotsExample.SlotsProofs
