module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Par.GhostAlong.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.Over.Thms

/-!
# Neel Krishnaswami's nominal restriction maps

At `bed92cca65c5cd18f093585f182c6932944f0ddc`, the maps in
`lean/SSA/Nom/Restriction.lean` take the nominal instance for the
domain before the codomain. Share the earlier map and proofs while
exposing this binder order for explicit applications.
-/

@[expose] public section

namespace SSA.Marked.Nom.Res

open SSA.Nom

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸]
  {X : Type*} [Nominal 𝔸 X] {Y : Type*} [Nominal 𝔸 Y]

/-- Map an equivariant function over a value with private names. -/
def map (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x) : Res 𝔸 X → Res 𝔸 Y :=
  SSA.Nom.Res.map f hf

@[simp] theorem map_mk (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x)
    (B : Finset 𝔸) (x : X) : map f hf (Res.mk B x) = Res.mk B (f x) :=
  SSA.Nom.Res.map_mk f hf B x

theorem map_smul (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x)
    (π : FinPerm 𝔸) (o : Res 𝔸 X) : map f hf (π • o) = π • map f hf o :=
  SSA.Nom.Res.map_smul f hf π o

theorem supp_map_subset (f : X → Y) (hf : ∀ (π : FinPerm 𝔸) (x : X), f (π • x) = π • f x)
    (o : Res 𝔸 X) : supp (𝔸 := 𝔸) (map f hf o) ⊆ supp o :=
  SSA.Nom.Res.supp_map_subset f hf o

end SSA.Marked.Nom.Res
