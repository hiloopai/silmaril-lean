module

public import Silmaril.Calculi.Forth.Typed.Defs

/-! # A sufficient static criterion for finite expansion -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T : Type}

/-- Direct dependencies count both alternatives of a branch. -/
def targets : Word A N P → List N
  | .lit _ | .prim _ => []
  | .call n => [n]
  | .branch l r => [l, r]

/-- Every named dependency in a declared body has strictly smaller rank.
Undeclared words may be recursive or ill-typed. -/
def Ranked (sig : Signatures N T) (dict : Dictionary A N P) (rank : N → Nat) : Prop :=
  ∀ n e ws, sig n = some e → dict n = some ws →
    ∀ w ∈ ws, ∀ k ∈ targets w, rank k < rank n

end Silmaril.Calculi.Forth.Typed
