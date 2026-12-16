module

public import Silmaril.SSA.BasePreservation.Expansion.Thms

/-!
# Root β steps that do not substitute for the stoup

New results on Neel Krishnaswami's *ssa-v2*, base S7.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.BasePreservation.RootBeta

open Ref SSA.Std BaseStructure
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy}

/-- Select the four value rules of `RegBeta`, excluding stoup substitution. -/
def valueHead : RTm (model N) Γ l .reg → Prop
  | .let_ .. | .letpair .. | .case .. => True
  | _ => False

/-- Select both projections among the label β rules. -/
def projection {k : sig.LTy} : RTm (model N) Γ l (.lab k) → Prop
  | .fst .. | .snd .. => True
  | _ => False

end SSA.BasePreservation.RootBeta
