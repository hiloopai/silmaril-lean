module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.Values.Defs
public import Silmaril.SSA.Isotope.LetCase.Syntactic.Premonoidal.Thms
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Values
import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.Unitors

/-! # The native value category: classes with pure representatives

On the native LetCase syntactic category (one-variable terms modulo repaired
`AbortEquiv`), LetCase syntax only:

- `pureHoms`: a hom is *pure* when its class has a pure representative. This
  property contains identities and is closed under composition, so
  `Value τ Φ pe` is a wide subcategory of the native quotient, with no new
  quotient. Pure homs are central (`isCentral_of_pure`). The converse is not
  claimed: purity is a syntactic property of some representative, not
  centrality.
- `valueIsTerminal`: the unit type is terminal in `Value`. A pure term of unit
  type is `()` (`unitEta` and `letBeta`).
- `valueFanIsLimit`: `X × Y` with the pure projections `let₂ x x₁` and
  `let₂ x x₀` is a binary product in `Value`. Pairing gives the lift. Its
  uniqueness is product eta for pure terms, from surjective pairing of
  variables, which is proved with pure `letBeta`, `pairBeta`, `pairEta` and
  `bindLetPair`.
- `Value.cartesianMonoidalCategory` comes from these chosen limits. The tensor
  objects and the unit are those of the computation category, definitionally
  (`value_tensorObj_obj`, `value_tensorUnit_obj`).
- `Value.braidedCategory` and the resulting `SymmetricCategory`.

Finite coproducts in `Value` and their preservation are in
`LetCase.Syntactic.ValueCoproducts`. `DistributiveTensor` on `Value` and the
distributive Freyd structure of the inclusion are in
`LetCase.Syntactic.ValueFreyd`.
-/

public section

namespace Silmaril.Isotope.LetCase.Syntactic

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Pure Refinement Tm)

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] (pe : ε)

local notation "Γ₀" => (Ctx.nil : Ctx Empty τ)
local notation "Eqv" => Silmaril.Isotope.LetCase.LocallyNameless.Equiv

/-! ## Term-level facts -/

theorem value_unit_eq {T : τ} {a : Tm Empty Φ 1} (ha : HasType Φ Γ₀ (.snoc .nil T) a unit)
    (hp : Pure pe a) : Eqv pe Γ₀ (.snoc .nil T) a .unit unit :=
  UnitorProofs.unit_eq pe ha hp

theorem value_pair_fst {T X Y : τ} {a b : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil T) a X) (hb : HasType Φ Γ₀ (.snoc .nil T) b Y)
    (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ (.snoc .nil T) (.let₁ (.pair a b) (Tm.underBinder fstTm)) a X :=
  ValueProofs.pair_fst pe ha hb hpa hpb

theorem value_pair_snd {T X Y : τ} {a b : Tm Empty Φ 1}
    (ha : HasType Φ Γ₀ (.snoc .nil T) a X) (hb : HasType Φ Γ₀ (.snoc .nil T) b Y)
    (hpa : Pure pe a) (hpb : Pure pe b) :
    Eqv pe Γ₀ (.snoc .nil T) (.let₁ (.pair a b) (Tm.underBinder sndTm)) b Y :=
  ValueProofs.pair_snd pe ha hb hpa hpb

theorem value_pure_eta {T X Y : τ} {c : Tm Empty Φ 1}
    (hc : HasType Φ Γ₀ (.snoc .nil T) c (product X Y)) (hpc : Pure pe c) :
    Eqv pe Γ₀ (.snoc .nil T) c
      (.pair (.let₁ c (Tm.underBinder fstTm)) (.let₁ c (Tm.underBinder sndTm))) (product X Y) :=
  ValueProofs.pure_eta pe hc hpc

/-! ## The wide subcategory of pure homs -/

/-- A hom is pure when its class has a pure representative. -/
@[expose] def pureHoms : MorphismProperty (Obj τ Φ pe) :=
  fun X Y f => ∃ a : Carrier Φ X.ty Y.ty, Pure pe a.1 ∧ Quotient.mk _ a = f

instance pureHoms_isMultiplicative : (pureHoms (τ := τ) (Φ := Φ) pe).IsMultiplicative where
  id_mem _ := ⟨⟨.bv 0, .bv⟩, .bv, rfl⟩
  comp_mem := by
    rintro _ _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨_, .let₁ ha (hb.rename _), rfl⟩

/-- **The native value category**: all objects, and the homs with a pure representative. -/
abbrev Value (τ Φ : Type) [TypeFormers τ] [HasTy Φ τ] {ε : Type} [HasEff Φ ε] (pe : ε) : Type :=
  WideSubcategory (pureHoms (τ := τ) (Φ := Φ) pe)

/-- The value hom of a pure representative. -/
@[expose] def valueHom {X Y : Value τ Φ pe} (a : Carrier Φ X.obj.ty Y.obj.ty) (h : Pure pe a.1) :
    X ⟶ Y :=
  ⟨Quotient.mk _ a, a, h, rfl⟩

/-- Pure homs are central in the computation category. -/
theorem pureHoms_central {X Y : Obj τ Φ pe} {f : X ⟶ Y} (hf : pureHoms pe f) :
    PremonoidalCategory.IsCentral f := by
  obtain ⟨a, ha, rfl⟩ := hf
  exact isCentral_of_pure pe a.2 ha

/-! ## Terminal object -/

/-- The unit object of `Value`. -/
@[expose] def unitValue : Value τ Φ pe := ⟨unitObj pe⟩

/-- `x ↦ ()`. -/
@[expose] def toUnitValue (X : Value τ Φ pe) : X ⟶ unitValue pe :=
  valueHom pe ⟨.unit, .unit⟩ .unit

theorem eq_toUnitValue {X : Value τ Φ pe} (f : X ⟶ unitValue pe) : f = toUnitValue pe X := by
  apply WideSubcategory.hom_ext
  obtain ⟨a, ha, h⟩ := f.property
  rw [← h]
  exact Quotient.sound (Refinement.equiv (value_unit_eq pe a.2 ha))

/-- **The unit type is terminal in `Value`.** -/
@[expose] def valueIsTerminal : IsTerminal (unitValue (τ := τ) (Φ := Φ) pe) :=
  IsTerminal.ofUniqueHom (toUnitValue pe) (fun _ f => eq_toUnitValue pe f)

/-! ## Binary products -/

/-- Pairing on the computation category. -/
@[expose] def pairHom {T X Y : Obj τ Φ pe} : (T ⟶ X) → (T ⟶ Y) → (T ⟶ X ⊗ Y) :=
  Quotient.map₂ (fun a b => ⟨.pair a.1 b.1, .pair a.2 b.2⟩) (fun _ _ ha _ _ hb => .pair ha hb)

/-- The first projection `let₂ x x₁`. -/
@[expose] def fstValue (X Y : Value τ Φ pe) : (⟨X.obj ⊗ Y.obj⟩ : Value τ Φ pe) ⟶ X :=
  valueHom pe ⟨fstTm, fstTm_hasType⟩ (fstTm_pure pe)

/-- The second projection `let₂ x x₀`. -/
@[expose] def sndValue (X Y : Value τ Φ pe) : (⟨X.obj ⊗ Y.obj⟩ : Value τ Φ pe) ⟶ Y :=
  valueHom pe ⟨sndTm, sndTm_hasType⟩ (sndTm_pure pe)

/-- Pairing of value homs. -/
@[expose] def liftValue {T X Y : Value τ Φ pe} (f : T ⟶ X) (g : T ⟶ Y) :
    T ⟶ (⟨X.obj ⊗ Y.obj⟩ : Value τ Φ pe) :=
  ⟨pairHom pe f.hom g.hom, by
    obtain ⟨a, ha, hfa⟩ := f.property
    obtain ⟨b, hb, hgb⟩ := g.property
    exact ⟨⟨.pair a.1 b.1, .pair a.2 b.2⟩, .pair ha hb, by rw [← hfa, ← hgb]; rfl⟩⟩

theorem liftValue_fst {T X Y : Value τ Φ pe} (f : T ⟶ X) (g : T ⟶ Y) :
    liftValue pe f g ≫ fstValue pe X Y = f := by
  apply WideSubcategory.hom_ext
  obtain ⟨a, ha, hfa⟩ := f.property
  obtain ⟨b, hb, hgb⟩ := g.property
  change pairHom pe f.hom g.hom ≫ _ = f.hom
  rw [← hfa, ← hgb]
  exact Quotient.sound (Refinement.equiv (value_pair_fst pe a.2 b.2 ha hb))

theorem liftValue_snd {T X Y : Value τ Φ pe} (f : T ⟶ X) (g : T ⟶ Y) :
    liftValue pe f g ≫ sndValue pe X Y = g := by
  apply WideSubcategory.hom_ext
  obtain ⟨a, ha, hfa⟩ := f.property
  obtain ⟨b, hb, hgb⟩ := g.property
  change pairHom pe f.hom g.hom ≫ _ = g.hom
  rw [← hfa, ← hgb]
  exact Quotient.sound (Refinement.equiv (value_pair_snd pe a.2 b.2 ha hb))

/-- **Uniqueness of pairing**: a value hom into a product is the pair of its
projections. -/
theorem eq_liftValue {T X Y : Value τ Φ pe} (m : T ⟶ (⟨X.obj ⊗ Y.obj⟩ : Value τ Φ pe)) :
    m = liftValue pe (m ≫ fstValue pe X Y) (m ≫ sndValue pe X Y) := by
  apply WideSubcategory.hom_ext
  obtain ⟨c, hc, hm⟩ := m.property
  change m.hom = pairHom pe (m.hom ≫ _) (m.hom ≫ _)
  rw [← hm]
  exact Quotient.sound (Refinement.equiv (value_pure_eta pe c.2 hc))

/-- The chosen binary fan on `X ⊗ Y`. -/
@[expose] def valueFan (X Y : Value τ Φ pe) : BinaryFan X Y :=
  BinaryFan.mk (fstValue pe X Y) (sndValue pe X Y)

/-- **`X ⊗ Y` is a binary product in `Value`.** -/
@[expose] def valueFanIsLimit (X Y : Value τ Φ pe) : IsLimit (valueFan pe X Y) :=
  BinaryFan.IsLimit.mk _ (fun f g => liftValue pe f g)
    (fun f g => liftValue_fst pe f g) (fun f g => liftValue_snd pe f g)
    (fun f g m h₁ h₂ => by
      subst h₁ h₂
      exact eq_liftValue pe m)

/-! ## Cartesian monoidal structure -/

/-- **`Value` is cartesian monoidal**, with the chosen limits above. -/
instance Value.cartesianMonoidalCategory : CartesianMonoidalCategory (Value τ Φ pe) :=
  .ofChosenFiniteProducts ⟨asEmptyCone (unitValue pe), valueIsTerminal pe⟩
    (fun X Y => ⟨valueFan pe X Y, valueFanIsLimit pe X Y⟩)

instance Value.braidedCategory : BraidedCategory (Value τ Φ pe) :=
  .ofCartesianMonoidalCategory

/-- The value tensor is the computation tensor, definitionally. -/
theorem value_tensorObj_obj (X Y : Value τ Φ pe) : (X ⊗ Y).obj = X.obj ⊗ Y.obj := rfl

/-- The value unit is the computation unit, definitionally. -/
theorem value_tensorUnit_obj : (𝟙_ (Value τ Φ pe)).obj = 𝟙_ (Obj τ Φ pe) := rfl

end Silmaril.Isotope.LetCase.Syntactic
