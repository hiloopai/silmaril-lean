module

public import Silmaril.SSA.HeapSlice.Cartesian

/-! # Equivariant subsets of a family in Neel Krishnaswami's slice (§§2.1, 2.6) -/

@[expose] public section

namespace Silmaril.SSA.HeapSlice

open _root_.SSA.Nom CategoryTheory

variable {A W : Type} [Nominal A W] {X Y Z : Family A W}

/-- An invariant predicate on values with footprints. -/
structure Predicate (X : Family A W) where
  holds : X → Prop
  rename (π : FinPerm A) (x : X) : holds x → holds (π • x)

namespace Predicate

instance : CoeFun (Predicate X) (fun _ => X → Prop) := ⟨holds⟩

@[ext] theorem ext {P Q : Predicate X} (h : ∀ x, P x ↔ Q x) : P = Q := by
  cases P; cases Q; cases funext fun x => propext (h x); rfl

variable (P : Predicate X)

@[simp] theorem smul_iff (π : FinPerm A) (x : X) : P (π • x) ↔ P x :=
  ⟨fun h => by simpa using P.rename π⁻¹ _ h, P.rename π x⟩

/-- The action restricts to an invariant subset. -/
@[implicit_reducible] def Elements := {x : X // P x}

instance : Nominal A P.Elements where
  smul π x := ⟨π • x.val, P.rename π x.val x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul π σ _ := Subtype.ext (mul_smul π σ _)
  exists_supports x := by
    obtain ⟨s, h⟩ := Nominal.exists_supports (𝔸 := A) x.val
    exact ⟨s, fun π e => Subtype.ext (h π e)⟩

@[implicit_reducible] def sub : Family A W where
  carrier := P.Elements
  fp x := X.fp x.val
  fp_smul π x := X.fp_smul π x.val

def incl : P.sub ⟶ X := ⟨Subtype.val, fun _ _ => rfl, fun _ => rfl⟩

def factor (f : Y ⟶ X) (h : ∀ y, P (f y)) : Y ⟶ P.sub :=
  ⟨fun y => ⟨f y, h y⟩, fun π y => Subtype.ext (Hom.map_smul f π y), Hom.map_fp f⟩

theorem factor_incl (f : Y ⟶ X) (h : ∀ y, P (f y)) : P.factor f h ≫ P.incl = f := rfl

def preimage (f : Y ⟶ X) : Predicate Y where
  holds y := P (f y)
  rename π y h := by rw [Hom.map_smul]; exact P.rename π _ h

def image (f : X ⟶ Y) : Predicate Y where
  holds y := ∃ x, P x ∧ f x = y
  rename π _ h := by
    obtain ⟨x, hx, rfl⟩ := h
    exact ⟨π • x, P.rename π x hx, Hom.map_smul f π x⟩

def range (f : Y ⟶ X) : Predicate X where
  holds x := ∃ y, f y = x
  rename π _ h := by
    obtain ⟨y, rfl⟩ := h
    exact ⟨π • y, Hom.map_smul f π y⟩

@[simp] theorem range_incl : range P.incl = P :=
  ext fun x => ⟨fun ⟨v, e⟩ => e ▸ v.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

end Predicate

theorem mono_of_injective (f : X ⟶ Y) (h : Function.Injective f) : Mono f :=
  ⟨fun {Z} _ _ e => Hom.ext fun z => h (congrArg (fun k : Z ⟶ Y => k z) e)⟩

instance (P : Predicate X) : Mono P.incl := mono_of_injective P.incl Subtype.val_injective

end Silmaril.SSA.HeapSlice
