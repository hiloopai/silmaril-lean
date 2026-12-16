module

public import Silmaril.SSA.BasePreservation.RootBeta.Thms

/-! Two nonrecursive loops testing (S7) in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `notes/lab-assertions-theory.md` §1.8. -/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.FixBeta

open Ref SSA.Std Invariant
open Silmaril.SSA.StoupRead (someZero)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k : sig.LTy}

/-- One fix-β step. It inserts both the exit and the loop itself. -/
def unfoldOnce (s : RTm (model N) Γ l (.lab j)) (t : RTm (model N) Γ (.prod j k) (.lab k)) :
    RTm (model N) Γ l (.lab k) := t.ssubst (.pair s (.fix s t))

variable (N)

namespace Read

/-- Read the location in the environment and return unit. -/
def exit : RTm (model N) [loc] finish (.lab finish) := .lam (BaseStructure.Read.readJump (.var (.s .z)))

/-- Observe that some zero cell exists, then immediately take the exit. -/
def body : RTm (model N) [loc] (.prod finish finish) (.lab finish) :=
  .lam (.observe .unit someZero (.app (.fst .stoup) .unit))

def input (φ : Fx) : LTyR (model N) [loc] finish := .arr .unit (Invariant.cell N).wk φ

def out : LTyR (model N) [loc] finish := .arr .unit .top .one

end Read

namespace Release

/-- Forward the acquired address to the exit and never take a back edge. -/
def body : RTm (model N) Γ (.prod (.arr loc) (.arr loc)) (.lab (.arr loc)) :=
  (entry N).ssubst (.fst .stoup)

end Release
end SSA.BasePreservation.FixBeta
