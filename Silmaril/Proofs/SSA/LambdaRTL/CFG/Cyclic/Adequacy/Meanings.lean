module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Institution.Defs

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Proofs

open Silmaril.Elgot Comparison

variable {V K F α D : Type} {M : Type → Type}
  [DecidableEq V] [DecidableEq K] [Monad M] [LawfulMonad M] [Iterate M]
  (E : Reading V K M α D)

theorem rtl_bijective : Function.Bijective (E.rtlMeaning (F := F)) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun g h eq => Quotient.sound ?_
    intro m σ
    exact E.faithful (congrArg (fun b => b.val m σ) eq)
  · rintro ⟨_, g, rfl⟩
    exact ⟨Quotient.mk _ g, Subtype.ext (funext fun m => funext fun σ => (E.rtl_eq g m σ).symm)⟩

theorem ssa_bijective : Function.Bijective (E.ssaMeaning (F := F)) := by
  constructor
  · intro x y
    refine Quotient.inductionOn₂ x y fun g h eq => Quotient.sound ?_
    intro m σ
    exact E.faithful (congrArg (fun b => b.val m σ) eq)
  · rintro ⟨_, g, rfl⟩
    exact ⟨Quotient.mk _ g, Subtype.ext (funext fun m => funext fun σ => (E.ssa_eq g m σ).symm)⟩

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.Proofs
