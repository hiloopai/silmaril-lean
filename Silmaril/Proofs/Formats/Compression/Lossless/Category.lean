module

public import Silmaril.Formats.Compression.Lossless.Category.Defs
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Types.Basic

@[expose] public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Category

universe u

variable {α : Type u}

open CategoryTheory
open Silmaril.Formats.Compression.Lossless

theorem id_rename (A : NamedFamily α) : (𝟙 A : NamedFamily.Hom A A).rename = id := rfl

theorem comp_rename {A B C : NamedFamily α} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : NamedFamily.Hom A C).rename = (g : NamedFamily.Hom B C).rename ∘ (f : NamedFamily.Hom A B).rename :=
  rfl

theorem names_faithful {A B : NamedFamily α} {f g : A ⟶ B} (h : names.map f = names.map g) : f = g := by
  apply NamedFamily.Hom.ext
  have := congrArg (fun h : A.Names ⟶ B.Names => (ConcreteCategory.hom h : A.Names → B.Names)) h
  exact this

theorem exact_id (A : NamedFamily α) : (𝟙 A : NamedFamily.Hom A A).Exact :=
  ⟨Function.bijective_id, fun _ => rfl⟩

theorem exact_comp {A B C : NamedFamily α} {f : A ⟶ B} {g : B ⟶ C}
    (hf : (f : NamedFamily.Hom A B).Exact) (hg : (g : NamedFamily.Hom B C).Exact) :
    (f ≫ g : NamedFamily.Hom A C).Exact :=
  ⟨hg.1.comp hf.1, fun s => (hg.2 _).trans (hf.2 s)⟩

theorem exact_isIso {A B : NamedFamily α} {f : A ⟶ B} (hf : (f : NamedFamily.Hom A B).Exact) : IsIso f := by
  refine ⟨⟨exactInverse f hf, ?_, ?_⟩⟩
  · apply NamedFamily.Hom.ext
    funext s
    exact (Equiv.ofBijective _ hf.1).symm_apply_apply s
  · apply NamedFamily.Hom.ext
    funext t
    exact (Equiv.ofBijective _ hf.1).apply_symm_apply t

/-- Every isomorphism is an exact renaming. -/
theorem iso_exact {A B : NamedFamily α} (i : A ≅ B) : (i.hom : NamedFamily.Hom A B).Exact := by
  have left : (i.inv : NamedFamily.Hom B A).rename ∘ (i.hom : NamedFamily.Hom A B).rename = id :=
    congrArg NamedFamily.Hom.rename i.hom_inv_id
  have right : (i.hom : NamedFamily.Hom A B).rename ∘ (i.inv : NamedFamily.Hom B A).rename = id :=
    congrArg NamedFamily.Hom.rename i.inv_hom_id
  refine ⟨⟨(i.hom : NamedFamily.Hom A B).injective, fun t => ⟨(i.inv : NamedFamily.Hom B A).rename t,
    congrFun right t⟩⟩, fun s => le_antisymm ?_ ((i.hom : NamedFamily.Hom A B).widen s)⟩
  have back := (i.inv : NamedFamily.Hom B A).widen ((i.hom : NamedFamily.Hom A B).rename s)
  rwa [show (i.inv : NamedFamily.Hom B A).rename ((i.hom : NamedFamily.Hom A B).rename s) = s from
    congrFun left s] at back

section PMap

variable {K : Type}

/-- Support inclusion preserves identities. -/
theorem inclusion_refl (P : PMap α K) : inclusion (le_refl P) = 𝟙 (ofPMap P) := NamedFamily.Hom.ext rfl

/-- Support inclusion preserves composition. -/
theorem inclusion_trans {P Q R : PMap α K} (pq : P ≤ Q) (qr : Q ≤ R) :
    inclusion (pq.trans qr) = inclusion pq ≫ inclusion qr := NamedFamily.Hom.ext rfl

theorem inclusion_rename {P Q : PMap α K} (le : P ≤ Q) (k : (ofPMap P).Names) :
    ((inclusion le : NamedFamily.Hom _ _).rename k).1 = k.1 := rfl

/-- A support-inclusion morphism reflects the order: the embedding's image is
the inclusion-on-support morphisms. -/
theorem le_of_inclusion {P Q : PMap α K} (f : ofPMap P ⟶ ofPMap Q)
    (along : ∀ k, ((f : NamedFamily.Hom _ _).rename k).1 = k.1) : P ≤ Q := by
  intro k
  cases hP : P k with
  | bot => exact bot_le
  | coe e =>
    have bound : P k ≠ ⊥ := by rw [hP]; exact WithBot.coe_ne_bot
    set r := (f : NamedFamily.Hom _ _).rename ⟨k, bound⟩ with hr
    have same : r.1 = k := along _
    have target : Q r.1 ≠ ⊥ := r.2
    have widen : fill P k ≤ fill Q r.1 := (f : NamedFamily.Hom _ _).widen ⟨k, bound⟩
    rw [same] at target widen
    unfold fill at widen
    rw [hP] at widen
    cases hQ : Q k with
    | bot => exact absurd hQ target
    | coe e' =>
      rw [hQ] at widen
      exact WithBot.coe_le_coe.mpr widen

end PMap

end Silmaril.Proofs.Formats.Compression.Lossless.Category
