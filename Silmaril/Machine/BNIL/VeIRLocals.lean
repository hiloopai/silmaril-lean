module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

/-- The backing word is readable even when the adjacent flag is zero.
    Only a source expression read checks that flag. -/
def localWrites (base dst : Nat) (value flag : Word) : List Write :=
  [(num (valSlot base dst), value), (num (initSlot base dst), flag)]

def setLocal (base dst : Nat) (v : Word) : List Write :=
  localWrites base dst v (num 1)

/-- Initialize a fresh activation. Arguments are evaluated on the incoming
    heap, even when the reserved slice has been used by a previous call. -/
def enter (base : Nat) (fn : Function) (args : List Word) : List Write :=
  (List.range fn.locals).flatMap (fun i => localWrites base i (num 0) (num 0)) ++
    (fn.params.zip args).flatMap (fun (i, arg) => setLocal base i arg)

/-- Copy both components from the incoming heap. The caller checks phi edge
    coverage and source and destination bounds before lowering. -/
def copyPhis (base prev : Nat) (phis : List Phi) : List Write :=
  phis.flatMap fun phi =>
    match phi.incoming.find? (·.1 == prev) with
    | some (_, src) =>
      localWrites base phi.dst (cell (valSlot base src)) (cell (initSlot base src))
    | none => []

end Silmaril.Machine.BNIL.VeIR.Plan
