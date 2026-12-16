module

public import Silmaril.SSA.BasePreservation.Expansion.Thms
public import Silmaril.SSA.BasePreservation.Expansion.Value.Thms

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

namespace Test

open Expansion.Value

/-- Five ways to bind the known left bit to the probe. -/
inductive Form
  | let_ | pair | inl | inr | arrow

variable (N)

/-- A constant left bit makes the existing observation functional. -/
noncomputable def reduced : RTm (model N) [] (.arr .unit) .reg := probe N (.inl .unit)

/-- With a bit variable the same test is ambiguous on some environments. -/
noncomputable def redex : Form → RTm (model N) [] (.arr .unit) .reg
  | .let_ => .let_ (.inl .unit) (probe N (.var .z))
  | .pair => .letpair (.pair .unit (.inl .unit)) (probe N (.var .z))
  | .inl => .case (.inl (.inl .unit)) (probe N (.var .z)) (probe N (.var .z))
  | .inr => .case (.inr (.inl .unit)) (probe N (.var .z)) (probe N (.var .z))
  | .arrow => .app (.lam (probe N (.var .z))) (.inl .unit)

end Test
end SSA.BasePreservation.RootBeta
