module

public import Silmaril.SSA.Krishnaswami.Std.MetaAx.Thms

/-! # Single typed instances of Neel Krishnaswami's concurrent law table -/

@[expose] public section

namespace SSA.HavocAllocation

open Ref SSA.Std

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "D" => CDer (specs A) (eff A) (ax A)

/-- One region equation obtainable by the rule of laws, with all its
typing premises derivable in the original calculus. This excludes
equations obtained only by transitivity or in a larger context. -/
def Direct : CJudg (thr A) (eff A) → Prop
  | .eqReg b L s t P =>
      CLaw (eff A) (ax A) D b L s t P ∧
      (∃ ε, D (.reg .part L s P ε)) ∧ (∃ δ, D (.reg .part L t P δ))
  | _ => False

end SSA.HavocAllocation
