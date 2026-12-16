module

public import Silmaril.SSA.ImplementationMaps.Model.Thms

/-! # Name restrictions in Neel Krishnaswami's *ssa-v2* §0.5 (I5), (I7) -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- The last clause of (I5) at a nonfresh action instance. -/
def Unbound (M : Machine 𝔸 S W) (a : S.Act) : Prop :=
  ∀ w O, M.step a w = some O → ∀ o ∈ O, ∃ x v, o = Res.mk ∅ (x, v)

/-- The allocation clause of (I7), with the signature's representation of a name. -/
def Allocates (M : Machine 𝔸 S W) (a : S.Act) (loc : 𝔸 → S.R a) : Prop :=
  ∀ w O, M.step a w = some O → ∀ o ∈ O, ∃ n v, o = Res.mk {n} (loc n, v)

end SSA.Ref.ImplementationMaps
