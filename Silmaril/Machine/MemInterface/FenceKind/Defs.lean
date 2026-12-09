module

public import Mathlib.CategoryTheory.Category.Basic

/-!
# Category of fence-kind types

**`FenceKindCat`** is the category whose
- **objects** are `FenceKindCat` values, each wrapping a carrier `Type` of fence
  kind labels, and
- **morphisms** `K ⟶ K'` are **injective functions** (renamings) on the carriers.

Injective functions are the right morphisms because a renaming should not
collapse distinct fence kinds: an `sfence` is not an `mfence`.  Composition of
injective functions is injective, and the identity is injective, so this is a
well-formed category.

The **initial object** is `PEmpty`: there is a unique injection `PEmpty → K`
for every type `K`, given by `PEmpty.elim`.

This file defines:
- `FenceKindCat`: the category of fence-kind types
- `FenceKindCat.instCategory`: the Category instance
- `FenceKindCat.Hom`: the subtype of injective functions
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.FenceKind

open CategoryTheory

/-- The category of fence-kind types with injective maps (renamings) as
morphisms.

An object wraps a carrier `Type` of fence-kind labels.  Using a structure
(rather than a bare `def FenceKindCat := Type`) prevents Lean from normalising
objects to `Type` and confusing our `Quiver` instance with Mathlib's
`Category Type`. -/
structure FenceKindCat : Type 1 where
  /-- The carrier type of fence-kind labels. -/
  carrier : Type

/-- Coerce a fence-kind object to its carrier type, so that
`k : K` is sugar for `k : K.carrier`.

Marked `@[reducible]` so the coercion is kernel-transparent: without it,
`base.withBarrier K` (which uses the coercion) is not definitionally equal
to `base.withBarrier K.carrier`, breaking `rfl` proofs in functors over
`FenceKindCat`. -/
@[reducible] instance : CoeSort FenceKindCat Type := ⟨FenceKindCat.carrier⟩

namespace FenceKindCat

/-- A morphism `K ⟶ K'` is an injective function (renaming of fence kinds). -/
def Hom (K K' : FenceKindCat) : Type :=
  { f : K → K' // Function.Injective f }

/-- Category instance: identity and composition of injective functions. -/
instance instCategory : CategoryTheory.Category.{0, 1} FenceKindCat where
  Hom    := Hom
  id   _ := ⟨id, Function.injective_id⟩
  comp f g := ⟨g.1 ∘ f.1, g.2.comp f.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The underlying function of a fence morphism. -/
abbrev Hom.fn {K K' : FenceKindCat} (f : K ⟶ K') : K → K' := f.1

/-- A fence morphism is injective. -/
theorem Hom.injective {K K' : FenceKindCat} (f : K ⟶ K') : Function.Injective f.fn :=
  f.2

/-- Two morphisms are equal iff their underlying functions are equal. -/
theorem Hom.ext {K K' : FenceKindCat} {f g : K ⟶ K'} (h : f.fn = g.fn) : f = g :=
  Subtype.ext h

/-- Two morphisms are equal iff they agree on every element. -/
theorem Hom.ext_iff {K K' : FenceKindCat} {f g : K ⟶ K'} :
    f = g ↔ ∀ k, f.fn k = g.fn k :=
  ⟨fun h k => congrFun (congrArg Subtype.val h) k,
   fun h => Subtype.ext (funext h)⟩

end FenceKindCat

end Silmaril.Machine.MemInterface.FenceKind
