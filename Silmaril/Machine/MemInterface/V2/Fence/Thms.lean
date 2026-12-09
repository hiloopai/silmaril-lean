module

public import Silmaril.Machine.MemInterface.V2.Fence.Defs

/-!
# Faithfulness of the fence functor

The fence functor `fenceFunctor base : FenceKindCat ⥤ Interface` is **faithful**:
distinct fence renamings give distinct interface morphisms.

**Proof**: if two renamings `ρ σ : K ⟶ K'` induce equal interface morphisms,
then in particular their command maps agree on every barrier command.  Taking
`cmd = barrier k` shows `ρ.fn k = σ.fn k` for all `k`, hence `ρ = σ`.

The same argument shows `FenceImage.inclusion base` is faithful.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Fence

open CategoryTheory
open MemInterface (Interface)
open FenceKind (FenceKindCat)

/-! ## Faithfulness of `fenceFunctor` -/

/-- If two fence renamings induce the same interface morphism, they are equal. -/
theorem fenceFunctor_map_injective (base : BaseConfig) {K K' : FenceKindCat}
    {ρ σ : K ⟶ K'} (h : (fenceFunctor base).map ρ = (fenceFunctor base).map σ) :
    ρ = σ := by
  apply FenceKind.FenceKindCat.Hom.ext
  funext k
  -- The morphisms have equal cmdMaps; apply both to `.barrier k`
  have hcmd := congr_arg Interface.Hom.cmdMap h
  -- Apply cmdMap equality to the barrier command `k`; both sides reduce definitionally
  -- to `V2.Cmd.barrier (ρ.fn k)` resp. `V2.Cmd.barrier (σ.fn k)`.
  -- `congr_fun hcmd (.barrier k)` gives an equality of cmdMap applications;
  -- unfold fenceHom to expose the barrier constructor, then apply injEq.
  have hk := congr_fun hcmd (.barrier k)
  -- Both sides of hk reduce at kernel level (full definitional equality) to
  -- V2.Cmd.barrier (ρ.fn k) and V2.Cmd.barrier (σ.fn k).  `simp` cannot help here
  -- because unfolding fenceFunctor.map requires pattern-matching on a functor structure
  -- whose `map` field is an implicit-argument lambda (simp's beta-reduction does not
  -- fire on `{..., map := fun {K K'} ρ => fenceHom base ρ, ...}.map ρ`).
  -- Instead, coerce `hk` to the explicit barrier form using `show _ from _`, which
  -- uses the kernel's full definitional equality check, then extract via `inj`.
  exact V2.Cmd.barrier.inj
    (show V2.Cmd.barrier (cfg := base.withBarrier K') (ρ.fn k) = V2.Cmd.barrier (σ.fn k)
     from hk)

/-- The fence functor is faithful. -/
instance fenceFunctor_faithful (base : BaseConfig) :
    (fenceFunctor base).Faithful where
  map_injective := fenceFunctor_map_injective base

/-! ## Faithfulness of `FenceImage.inclusion` -/

/-- The inclusion functor from the fence image into `Interface` is faithful. -/
instance FenceImage_inclusion_faithful (base : BaseConfig) :
    (FenceImage.inclusion base).Faithful where
  map_injective {_ _ _ _} h :=
    fenceFunctor_map_injective base h

end Silmaril.Machine.MemInterface.V2.Fence
