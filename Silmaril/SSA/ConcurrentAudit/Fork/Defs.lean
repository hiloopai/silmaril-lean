module

public import Silmaril.SSA.OuterSoundness.Thms

/-! A closed standard-heap instance of Neel Krishnaswami's T4 fork–join
example in `notes/concurrent/theorems.md`. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section

namespace SSA.ConcurrentAudit.Fork

open Ref SSA.Std
open scoped ProdAlg

noncomputable section

variable (A : Type) [DecidableEq A] [Infinite A]

/-- Both transfer formulas are empty, at level zero. -/
abbrev empty : FmlIn (thr A) [] := BodyIn.emp.fml 0

/-- No heap cells, obligations or handles are needed on entry. -/
abbrev pre := (empty A).assn.star (empty A).assn

/-- Each region just jumps to its own unit exit. -/
abbrev ret := CTm.retUnit (thr A) []

/-- Run the child and wait for its handle before returning. -/
def parallel := CTm.fork (empty A) (empty A) (ret A) (.join (.var .z) (ret A).wk)

/-- The literal right-hand side of the pinned equation. -/
def serial := CTm.slet (.lam (ret A).wk) (ret A)

end
end SSA.ConcurrentAudit.Fork
