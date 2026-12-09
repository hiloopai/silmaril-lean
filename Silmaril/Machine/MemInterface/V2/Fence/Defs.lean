module

public import Silmaril.Machine.MemInterface.V2.Defs
public import Silmaril.Machine.MemInterface.FenceKind.Defs

/-!
# Fence-induced subcategory of the V2 interface

For a fixed **base configuration** (address size, address space, memory access
descriptor, abort type), varying only the barrier / fence kind type, every
injective renaming of fence kinds `ρ : K ⟶ K'` induces a morphism of V2
interfaces `v2interface(base, K) ⟶ v2interface(base, K')`:
- Read and write commands map to themselves (they do not mention the barrier type).
- A barrier command `barrier k` maps to `barrier (ρ k)`.
- All reply adapters are identities (barrier replies are `Unit`).

The functor `fenceFunctor base : FenceKindCat ⥤ Interface` sends each fence-kind
type `K` to the V2 interface `v2interface(base, K)` and each renaming to the
induced morphism above.

This file defines:
- `BaseConfig`: a V2 configuration without the barrier type
- `BaseConfig.withBarrier`: construct a `V2.Config` from a `BaseConfig` and a type
- `fenceFunctor`: the functor `FenceKindCat ⥤ Interface`
- `FenceImage`: the restricted subcategory of `Interface` whose morphisms are
  fence-induced (not claiming to be a full subcategory of `Interface`)
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Fence

open CategoryTheory
open MemInterface (Interface)
open FenceKind (FenceKindCat)

/-! ## Base configuration -/

/-- A V2 base configuration: everything except the barrier type.  Extending a
`BaseConfig` with a barrier type `K` gives a full `V2.Config`. -/
structure BaseConfig where
  addrSize  : ℕ
  addrSpace : Type
  memAcc    : Type
  abort     : Type

/-- Extend a `BaseConfig` with a barrier type to get a `V2.Config`. -/
def BaseConfig.withBarrier (base : BaseConfig) (K : Type) : V2.Config where
  addrSize  := base.addrSize
  addrSpace := base.addrSpace
  memAcc    := base.memAcc
  abort     := base.abort
  barrier   := K

/-! ## Fence-induced interface morphism -/

/-- The interface morphism induced by a fence renaming `ρ : K → K'`.

- **Read commands**: `read n nt req` maps to `read n nt req` (unchanged).
- **Write commands**: `write n nt req d t` maps to itself (unchanged).
- **Barrier commands**: `barrier k` maps to `barrier (ρ k)`.
- **Reply adapters**: all identities (read/write replies are independent of `K`;
  barrier replies are `Unit`).
-/
def fenceHom {K K' : FenceKindCat}
    (base : BaseConfig) (ρ : K ⟶ K') :
    Interface.Hom (V2.interface (base.withBarrier K)) (V2.interface (base.withBarrier K')) where
  cmdMap cmd := match cmd with
    | .read  n nt req        => .read  n nt req
    | .write n nt req d t    => .write n nt req d t
    | .barrier k             => .barrier (ρ.fn k)
  -- Reply types never mention the barrier carrier (`Except abort (ReadResult n nt)`
  -- for reads/writes, `Unit` for barriers).  The adapter is therefore the identity
  -- for every command; case-split to let Lean unify the dependent types concretely.
  replyMap c r := match c with
    | .read  _ _ _     => r
    | .write _ _ _ _ _ => r
    | .barrier _       => r

/-! ## The fence functor -/

/-- The functor `FenceKindCat ⥤ Interface` sending each fence-kind type to the
corresponding V2 interface.

**Object map**: `K ↦ v2interface(base.withBarrier K)`.
**Morphism map**: each injective renaming `ρ : K ⟶ K'` maps to `fenceHom base ρ`.
-/
def fenceFunctor (base : BaseConfig) : FenceKindCat ⥤ Interface where
  obj K := V2.interface (base.withBarrier K)
  map {K K'} ρ := fenceHom base ρ
  -- `rfl` tactic uses reducible transparency, which cannot unfold `def fenceHom`
  -- or `instance instCategory`/`FenceKindCat.instCategory`.  `exact rfl` uses
  -- semireducible (default) transparency: regular `def`s and `instance`s unfold,
  -- so after `cases` each arm's LHS and RHS reduce to the same term.
  map_id K :=
    Interface.Hom.ext_of_eq
      (fun cmd => by cases cmd <;> exact rfl)
      (fun c r => by cases c <;> exact rfl)
  map_comp f g :=
    Interface.Hom.ext_of_eq
      (fun cmd => by cases cmd <;> exact rfl)
      (fun c r => by cases c <;> exact rfl)

/-! ## Fence-image restricted subcategory -/

/-- The **fence-image** of a base configuration: a category whose objects are
`V2.interface(base.withBarrier K)` for `K : FenceKindCat`, and whose morphisms
are exactly the fence-induced ones.

This is the image of `fenceFunctor base` as a category: not a full subcategory
(the `Interface` has richer morphisms), just the ones arising from barrier
renamings.  The natural inclusion into `Interface` is `FenceImage.inclusion`.
-/
structure FenceImage (base : BaseConfig) where
  /-- The barrier type for this object. -/
  barrierKind : FenceKindCat

/-- The category structure on the fence image: morphisms are renamings of the
barrier type, carried over via `fenceFunctor`. -/
instance FenceImage.instCategory (base : BaseConfig) :
    Category (FenceImage base) where
  Hom A B := A.barrierKind ⟶ B.barrierKind
  id A := 𝟙 A.barrierKind
  comp f g := f ≫ g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- The functor from the fence image to `Interface`, which is the inclusion
of fence-induced arrows. -/
def FenceImage.inclusion (base : BaseConfig) : FenceImage base ⥤ Interface where
  obj A := (fenceFunctor base).obj A.barrierKind
  map f := (fenceFunctor base).map f
  map_id A := (fenceFunctor base).map_id A.barrierKind
  map_comp f g := (fenceFunctor base).map_comp f g

end Silmaril.Machine.MemInterface.V2.Fence
