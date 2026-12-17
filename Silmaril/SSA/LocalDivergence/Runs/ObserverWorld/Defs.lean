module

public import Silmaril.SSA.Refinement.UniformSwap.Contact.FreshWorld.Thms
public import Silmaril.SSA.LocalDivergence.Runs.Observer.Thms

/-!
# Observer and lock table beside a standard SC loop

Independent work on **Neel Krishnaswami**, *ssa-v2*, concurrent refinement
§4.15 (O-env) at `8f748f171b5da6d8445bcfbf3fd90d1a9a075193`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Designated.SC.Std.ObserverWorld

open _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open Pool.UniformSwap.Contact
open scoped ProdAlg Pointwise

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
  {X Y Z : Type} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- The source-only world test on Krishnaswami's standard SC heap. -/
abbrev Test (sc : Finset 𝔸) (c : X → (thr 𝔸).Tr (Y ⊕ X)) (τ : X → Z) (x : X)
    (p : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml) := FreshWorld.Test (thr 𝔸).sem sc c τ x p

/-- One fitting named world, one private input atom and no
infinitely marked response to *any* fresh spelling in that world. -/
abbrev Obstruction (J : Set (X × Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)) (sc : Finset 𝔸)
    (c : X → (thr 𝔸).Tr (Y ⊕ X)) (τ : X → Z) : Prop :=
  FreshWorld.Obstruction (model 𝔸).Mt (thr 𝔸).sem J sc c τ

end SSA.Designated.SC.Std.ObserverWorld
