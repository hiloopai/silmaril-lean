module

public import Silmaril.SSA.KrishnaswamiSoundRuns.Thms

/-!
# Standard heap examples for Neel Krishnaswami's soundness on runs

Silmaril clients of *ssa-v2*, `lean/SSA/SC/Std/SoundRunsOrder.lean` and
`lean/SSA/RA/SafetyInstOrder.lean` at `91606423ed9193770e48350c67aa21fd6071f21c`.
See `NOTICES/KrishnaswamiSSA`. The examples date from 17 December 2026.
-/

@[expose] public section

namespace SSA.RunEffects.StandardExamples

open Designated Designated.Ref Designated.SC.Std
open scoped ProdAlg

/-- Keep the two inner effect rules and name-preserving uniformity at either flag. -/
def rules (_ : Bool) (c : SSA.Ref.CRuleD16) : Prop :=
  c ≠ .law ∧ c ≠ .det ∧ c ≠ .fixUnif ∧ c ≠ .roInv

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Derivations on the standard heap with the example rule set. -/
abbrev Der (j : CJudg (thr A) (eff A)) : Prop :=
  RunOrder.Ref.CDerOn (specs A).lift (eff A) (ax A) rules j

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {l k : SSA.Std.sigD16.LTy}

/-- The loop body selects the entry label from the pair of entry and recursive labels. -/
def exitLoop (t : CTm (thr A) Γ ξ l (.lab k)) : CTm (thr A) Γ ξ l (.lab k) :=
  .fix t (.fst .stoup)

end SSA.RunEffects.StandardExamples
