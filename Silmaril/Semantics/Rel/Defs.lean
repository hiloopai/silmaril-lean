module
public import Mathlib.Basic.Rel
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Category.RelCat
/-! Per-input undefined values and Kleisli/powerset monads are separate topics.
This file models whole-relation undefinedness by a distinct constructor.
-/

@[expose] public section
open CategoryTheory
namespace Silmaril
universe u v w x
abbrev Rel (α : Type u) (β : Type v) := α → β → Prop
namespace Rel
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
@[ext] theorem ext {R S : Rel α β} (h : ∀ a b, R a b ↔ S a b) : R = S := by
  funext a b
  exact propext (h a b)
def id : Rel α α := fun a b => a = b
def comp (R : Rel α β) (S : Rel β γ) : Rel α γ := fun a c => ∃ b, R a b ∧ S b c
scoped infixl:62 " ○ " => comp
@[simp] theorem id_comp (R : Rel α β) : id ○ R = R := by
  ext a b
  constructor
  · rintro ⟨a, rfl, h⟩; exact h
  · intro h; exact ⟨a, rfl, h⟩
@[simp] theorem comp_id (R : Rel α β) : R ○ id = R := by
  ext a b
  constructor
  · rintro ⟨c, h, rfl⟩; exact h
  · intro h; exact ⟨b, h, rfl⟩
theorem comp_assoc (R : Rel α β) (S : Rel β γ) (T : Rel γ δ) : (R ○ S) ○ T = R ○ (S ○ T) := by
  ext a d
  constructor
  · rintro ⟨c, ⟨b, hab, hbc⟩, hcd⟩; exact ⟨b, hab, c, hbc, hcd⟩
  · rintro ⟨b, hab, ⟨c, hbc, hcd⟩⟩; exact ⟨c, ⟨b, hab, hbc⟩, hcd⟩
theorem comp_mono {R R' : Rel α β} {S S' : Rel β γ} (hR : R ≤ R') (hS : S ≤ S') : R ○ S ≤ R' ○ S' := by
  intro a c h
  obtain ⟨b, hab, hbc⟩ := h
  exact ⟨b, hR _ _ hab, hS _ _ hbc⟩
def LeftTotal (R : Rel α β) : Prop := ∀ a, ∃ b, R a b
def GloballyNonempty (R : Rel α β) : Prop := ∃ a b, R a b
def empty : Rel α β := fun _ _ => False
theorem leftTotal_id : LeftTotal (id : Rel α α) := fun a => ⟨a, rfl⟩
theorem leftTotal_comp {R : Rel α β} {S : Rel β γ} (hR : LeftTotal R) (hS : LeftTotal S) : LeftTotal (R ○ S) := by
  intro a; obtain ⟨b, hab⟩ := hR a; obtain ⟨c, hbc⟩ := hS b; exact ⟨c, ⟨b, hab, hbc⟩⟩
def toSetRel (R : Rel α β) : SetRel α β := {p | R p.1 p.2}
def ofSetRel (R : SetRel α β) : Rel α β := fun a b => (a, b) ∈ R
@[simp] theorem ofSetRel_toSetRel (R : Rel α β) : ofSetRel (toSetRel R) = R := rfl
@[simp] theorem toSetRel_ofSetRel (R : SetRel α β) : toSetRel (ofSetRel R) = R := by ext ⟨a, b⟩; rfl
@[simp] theorem toSetRel_id : toSetRel (id : Rel α α) = SetRel.id := by ext ⟨a, b⟩; rfl
@[simp] theorem toSetRel_comp (R : Rel α β) (S : Rel β γ) : toSetRel (R ○ S) = SetRel.comp (toSetRel R) (toSetRel S) := by ext ⟨a, c⟩; rfl
theorem toSetRel_mono {R S : Rel α β} (h : R ≤ S) : toSetRel R ⊆ toSetRel S := by intro ⟨a,b⟩ hab; exact h a b hab
theorem leftTotal_iff_dom_eq_univ {R : Rel α β} : LeftTotal R ↔ (toSetRel R).dom = Set.univ := by
  constructor
  · intro h; ext a; simp only [Set.mem_univ, SetRel.mem_dom]; constructor
    · intro _; trivial
    · intro _; obtain ⟨b, hb⟩ := h a; exact ⟨b, hb⟩
  · intro h a
    have ha : a ∈ (toSetRel R).dom := by
      rw [h]
      exact Set.mem_univ a
    change ∃ b, R a b at ha
    exact ha
end Rel

abbrev RelCat := CategoryTheory.RelCat
structure LeftTotalRel (α : Type u) (β : Type v) where
  rel : Rel α β
  left_total : Rel.LeftTotal rel
namespace LeftTotalRel
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
@[ext] theorem ext {R S : LeftTotalRel α β} (h : R.rel = S.rel) : R = S := by cases R; cases S; cases h; rfl
instance : PartialOrder (LeftTotalRel α β) := PartialOrder.lift (fun R : LeftTotalRel α β => R.rel) (fun _ _ h => ext h)
def id : LeftTotalRel α α := ⟨Rel.id, Rel.leftTotal_id⟩
def comp (R : LeftTotalRel α β) (S : LeftTotalRel β γ) : LeftTotalRel α γ := ⟨Rel.comp R.rel S.rel, Rel.leftTotal_comp R.left_total S.left_total⟩
scoped infixl:62 " ○ " => comp
@[simp] theorem id_comp (R : LeftTotalRel α β) : id ○ R = R := by apply ext; exact Rel.id_comp R.rel
@[simp] theorem comp_id (R : LeftTotalRel α β) : R ○ id = R := by apply ext; exact Rel.comp_id R.rel
theorem comp_assoc (R : LeftTotalRel α β) (S : LeftTotalRel β γ) (T : LeftTotalRel γ δ) : (R ○ S) ○ T = R ○ (S ○ T) := by apply ext; exact Rel.comp_assoc R.rel S.rel T.rel
def toRel (R : LeftTotalRel α β) : Rel α β := R.rel
theorem toRel_injective : Function.Injective (toRel : LeftTotalRel α β → Rel α β) := by intro R S h; exact ext h
end LeftTotalRel
def LeftTotalRelCat := Type u
namespace LeftTotalRelCat
instance : Category (LeftTotalRelCat) where
  Hom X Y := LeftTotalRel X Y
  id _ := LeftTotalRel.id
  comp f g := LeftTotalRel.comp f g
  id_comp := by intro _ _ f; exact LeftTotalRel.id_comp f
  comp_id := by intro _ _ f; exact LeftTotalRel.comp_id f
  assoc := by intro _ _ _ _ f g h; exact LeftTotalRel.comp_assoc f g h
end LeftTotalRelCat

namespace LeftTotalRelCat

def toRelFunctor : LeftTotalRelCat ⥤ RelCat where
  obj X := X
  map f := ⟨Rel.toSetRel f.rel⟩
  map_id := by intro; rfl
  map_comp := by intro _ _ _ f g; rfl

instance toRelFunctor_faithful : toRelFunctor.Faithful where
  map_injective {X Y} f g h := by
    apply LeftTotalRel.ext
    apply Rel.ext
    intro a b
    have hp := congrArg (fun k : RelCat.Hom X Y => (a, b) ∈ k.rel) h
    change ((a, b) ∈ Rel.toSetRel f.rel) = ((a, b) ∈ Rel.toSetRel g.rel) at hp
    exact eq_iff_iff.mp hp

end LeftTotalRelCat

inductive UndefRel (α : Type u) (β : Type v) where
| rel (rel : Rel α β)
| undef
namespace UndefRel
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
def comp (R : UndefRel α β) (S : UndefRel β γ) : UndefRel α γ := match R,S with | .rel R,.rel S => .rel (Rel.comp R S) | _,_ => .undef
scoped infixl:62 " ○ " => comp
def id : UndefRel α α := .rel Rel.id
@[simp] theorem id_comp (R : UndefRel α β) : id ○ R = R := by cases R <;> simp [id, comp]
@[simp] theorem comp_id (R : UndefRel α β) : R ○ id = R := by cases R <;> simp [id, comp]
theorem comp_assoc (R : UndefRel α β) (S : UndefRel β γ) (T : UndefRel γ δ) : (R ○ S) ○ T = R ○ (S ○ T) := by cases R <;> cases S <;> cases T <;> simp [comp, Rel.comp_assoc]
def embed (R : Rel α β) : UndefRel α β := .rel R
theorem embed_injective : Function.Injective (embed : Rel α β → UndefRel α β) := by intro R S h; cases h; rfl
end UndefRel
def UndefRelCat := Type u
namespace UndefRelCat
instance : Category (UndefRelCat) where
  Hom X Y := UndefRel X Y
  id _ := UndefRel.id
  comp f g := UndefRel.comp f g
  id_comp := by intro _ _ f; exact UndefRel.id_comp f
  comp_id := by intro _ _ f; exact UndefRel.comp_id f
  assoc := by intro _ _ _ _ f g h; exact UndefRel.comp_assoc f g h
end UndefRelCat

namespace UndefRelCat

def embedFunctor : RelCat ⥤ UndefRelCat where
  obj X := X
  map f := UndefRel.embed (Rel.ofSetRel f.rel)
  map_id := by intro; rfl
  map_comp := by intro _ _ _ f g; rfl

instance embedFunctor_faithful : embedFunctor.Faithful where
  map_injective {X Y} f g h := by
    cases f with
    | ofRel f =>
      cases g with
      | ofRel g =>
        apply RelCat.Hom.ext
        apply Set.ext
        intro p
        have hp := congrArg (fun k : UndefRel X Y =>
          match k with | .rel r => p ∈ Rel.toSetRel r | .undef => False) h
        exact eq_iff_iff.mp hp

end UndefRelCat
inductive TotalUndefRel (α : Type u) (β : Type v) where
| rel (rel : LeftTotalRel α β)
| undef
namespace TotalUndefRel
variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
def comp (R : TotalUndefRel α β) (S : TotalUndefRel β γ) : TotalUndefRel α γ := match R,S with | .rel R,.rel S => .rel (LeftTotalRel.comp R S) | _,_ => .undef
scoped infixl:62 " ○ " => comp
def id : TotalUndefRel α α := .rel LeftTotalRel.id
@[simp] theorem id_comp (R : TotalUndefRel α β) : id ○ R = R := by cases R <;> simp [id, comp]
@[simp] theorem comp_id (R : TotalUndefRel α β) : R ○ id = R := by cases R <;> simp [id, comp]
theorem comp_assoc (R : TotalUndefRel α β) (S : TotalUndefRel β γ) (T : TotalUndefRel γ δ) : (R ○ S) ○ T = R ○ (S ○ T) := by cases R <;> cases S <;> cases T <;> simp [comp, LeftTotalRel.comp_assoc]
def embed (R : LeftTotalRel α β) : TotalUndefRel α β := .rel R
def toUndef : TotalUndefRel α β → UndefRel α β | .rel R => .rel R.rel | .undef => .undef
@[simp] theorem toUndef_embed (R : LeftTotalRel α β) : toUndef (embed R) = UndefRel.embed R.rel := rfl
theorem toUndef_comp (R : TotalUndefRel α β) (S : TotalUndefRel β γ) : toUndef (comp R S) = UndefRel.comp (toUndef R) (toUndef S) := by cases R <;> cases S <;> rfl
end TotalUndefRel
def TotalUndefRelCat := Type u
namespace TotalUndefRelCat
instance : Category (TotalUndefRelCat) where
  Hom X Y := TotalUndefRel X Y
  id _ := TotalUndefRel.id
  comp f g := TotalUndefRel.comp f g
  id_comp := by intro _ _ f; exact TotalUndefRel.id_comp f
  comp_id := by intro _ _ f; exact TotalUndefRel.comp_id f
  assoc := by intro _ _ _ _ f g h; exact TotalUndefRel.comp_assoc f g h
def toUndefFunctor : TotalUndefRelCat ⥤ UndefRelCat where
  obj X := X
  map f := TotalUndefRel.toUndef f
  map_id := by intro; rfl
  map_comp := by intro _ _ _ f g; exact TotalUndefRel.toUndef_comp f g

instance toUndefFunctor_faithful : toUndefFunctor.Faithful where
  map_injective {X Y} f g h := by
    cases f with
    | undef => cases g with
      | undef => rfl
      | rel g => cases h
    | rel f =>
      cases g with
      | undef => cases h
      | rel g =>
        apply congrArg TotalUndefRel.rel
        apply LeftTotalRel.ext
        apply Rel.ext
        intro a b
        have hp := congrArg (fun k : UndefRel X Y =>
          match k with | .rel r => r a b | .undef => False) h
        exact eq_iff_iff.mp hp

end TotalUndefRelCat

namespace LeftTotalRelCat

def toTotalUndefFunctor : LeftTotalRelCat ⥤ TotalUndefRelCat where
  obj X := X
  map f := TotalUndefRel.embed f
  map_id := by intro; rfl
  map_comp := by intro _ _ _ f g; rfl

instance toTotalUndefFunctor_faithful : toTotalUndefFunctor.Faithful where
  map_injective {X Y} f g h := by
    cases h
    rfl

def toUndefFunctor : LeftTotalRelCat ⥤ UndefRelCat where
  obj X := X
  map f := UndefRel.embed f.rel
  map_id := by intro; rfl
  map_comp := by intro _ _ _ f g; rfl



end LeftTotalRelCat
end Silmaril
