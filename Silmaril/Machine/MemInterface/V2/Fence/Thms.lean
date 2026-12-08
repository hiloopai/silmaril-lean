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

-- Mirror the priority bump from Defs so that `K ⟶ K'` elaborates to
-- `FenceKindCat.Hom K K'` (injective functions) in this file too.
attribute [local instance 1000] FenceKindCat.instCategory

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
  have hk : V2.Cmd.barrier (ρ.fn k) = V2.Cmd.barrier (σ.fn k) :=
    congr_fun hcmd (.barrier k)
  -- Constructor injection: `barrier a = barrier b → a = b`
  simp only [V2.Cmd.barrier.injEq] at hk
  exact hk

/-- The fence functor is faithful. -/
instance fenceFunctor_faithful (base : BaseConfig) :
    (fenceFunctor base).Faithful where
  map_injective := fenceFunctor_map_injective base

/-! ## Faithfulness of `FenceImage.inclusion` -/

/-- The inclusion functor from the fence image into `Interface` is faithful. -/
instance FenceImage_inclusion_faithful (base : BaseConfig) :
    (FenceImage.inclusion base).Faithful where
  map_injective {A B ρ σ} h :=
    fenceFunctor_map_injective base h

end Silmaril.Machine.MemInterface.V2.Fence
