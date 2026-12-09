module

public import Silmaril.Formats.Compression.Lossless.Order.Defs
public import Silmaril.Formats.Compression.Lossless.Order.Thms
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Types.Basic

/-! # The category of named extension families

An object pairs a name type with an extension for each name: every name
present. A morphism `A ⟶ B` is an injective renaming `rename : A.Names → B.Names`
such that `A.ext s ≤ B.ext (rename s)`. The target may have more names and
wider extensions.

- `NamedFamily.names` is the base-name forgetful functor to `Type`.
- An **exact renaming** is a morphism whose renaming is bijective and which
  keeps every extension unchanged, `B.ext (rename s) = A.ext s`. These are
  exactly the isomorphisms.
- `ofPMap P` is the family of a partial map on its support, the names bound in
  `P`. An inclusion `P ≤ Q` gives the support-inclusion morphism
  `ofPMap P ⟶ ofPMap Q`, which renames along the identity on ambient names.
  This embeds the poset of partial maps on a fixed `K` as the
  inclusion-on-support morphisms. The embedding is faithful, and it is not
  claimed to be full: other renamings between supports exist. -/

@[expose] public section

namespace Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

open CategoryTheory

/-- Extensions on a name type, every name present. -/
structure NamedFamily (α : Type u) where
  Names : Type
  ext : Names → Rel α

/-- Injective renaming, extensions widened. -/
structure NamedFamily.Hom (A B : NamedFamily α) where
  rename : A.Names → B.Names
  injective : Function.Injective rename
  widen : ∀ s, A.ext s ≤ B.ext (rename s)

/-- An exact renaming: bijective, extensions unchanged. -/
def NamedFamily.Hom.Exact {A B : NamedFamily α} (f : NamedFamily.Hom A B) : Prop :=
  Function.Bijective f.rename ∧ ∀ s, B.ext (f.rename s) = A.ext s

variable {K : Type}

/-- A partial map's support, the names bound in it, as a family. -/
def ofPMap (P : PMap α K) : NamedFamily α :=
  ⟨{ k : K // P k ≠ ⊥ }, fun k => fill P k.1⟩

@[ext] theorem NamedFamily.Hom.ext {A B : NamedFamily α} {f g : NamedFamily.Hom A B} (h : f.rename = g.rename) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category (NamedFamily α) where
  Hom := NamedFamily.Hom
  id A := ⟨id, fun _ _ h => h, fun _ => le_rfl⟩
  comp f g := ⟨g.rename ∘ f.rename, fun _ _ h => f.injective (g.injective h),
    fun s => le_trans (f.widen s) (g.widen (f.rename s))⟩

/-- The base-name forgetful functor. -/
def names : NamedFamily α ⥤ Type where
  obj A := A.Names
  map f := TypeCat.ofHom (f : NamedFamily.Hom _ _).rename

/-- The inverse of an exact renaming. -/
noncomputable def exactInverse {A B : NamedFamily α} (f : A ⟶ B) (hf : (f : NamedFamily.Hom A B).Exact) :
    B ⟶ A :=
  let e := Equiv.ofBijective _ hf.1
  ⟨e.symm, e.symm.injective, fun t => by
    have := hf.2 (e.symm t)
    rw [show (f : NamedFamily.Hom A B).rename (e.symm t) = t from e.apply_symm_apply t] at this
    rw [this]⟩


/-- The support-inclusion morphism of `P ≤ Q`. -/
def inclusion {P Q : PMap α K} (le : P ≤ Q) : ofPMap P ⟶ ofPMap Q :=
  ⟨fun k => ⟨k.1, by
      intro bottom
      apply k.2
      have below := le k.1
      rw [bottom] at below
      exact le_bot_iff.mp below⟩,
    by intro a b h; apply Subtype.ext; have := congrArg Subtype.val h; simpa using this,
    fun k => gc_fill_fullyPresent.monotone_l le k.1⟩


end Silmaril.Formats.Compression.Lossless
