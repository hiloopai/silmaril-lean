module

public import Silmaril.SSA.BasePreservation.Escape.Thms
public import Silmaril.SSA.BasePreservation.Invariant.Thms

/-!
# Returning a fresh name after the read-only round trip

A new test of S2 in Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and the companion S7 counterexample in `Invariant`.
-/

@[expose] public section
noncomputable section

namespace SSA.BasePreservation.Escape.Test

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard

variable (N : Type) [DecidableEq N] [Infinite N] {Γ : Ctx sig}

/-- Ignore the incoming unit and return a newly generated location. -/
def generate : RTm (model N) Γ (.arr Addr) (.lab (.arr .unit)) :=
  .lam (.new (.app .stoup (.var .z)))

/-- Empty the heap using the S7 program, then generate the result. -/
def issue : RTm (model N) (Addr :: Γ) (.arr Addr) .reg :=
  .slet (generate N) ((Invariant.receiver N).ssubst (Invariant.dispose N))

/-- Both the returned name and the empty heap are fixed for each witness. -/
def exit : LTyR (model N) Γ (.arr Addr) :=
  .arr Addr (freshExit (returnedName N Γ)) .one

/-- Replace the whole producer at a forwarding continuation. -/
def equation : Site.J N :=
  let P := Invariant.cell N (Γ := Γ)
  let r := RTm.app (I := model N) .stoup (.var .z : Tm sig .pure (Addr :: Addr :: Γ) Addr)
  .eqReg (exit N) (.slet (.lam r) (issue N)) (statement P (returnedName N _) r) P

end SSA.BasePreservation.Escape.Test
