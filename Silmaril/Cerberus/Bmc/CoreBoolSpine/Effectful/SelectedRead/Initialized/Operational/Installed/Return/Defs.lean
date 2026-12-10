module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed

open Core Core.Dynamics

namespace Return

variable (v : Signed) (b : Bool) (m : Mem.Concrete.State)

/-- The false arm has a Core value, but supplies no specified exit integer. -/
def value : Val :=
  if b then .loaded (.specified (.integer v.val)) else .loaded (.unspecified intTy)

def bodyResult : State := resultAt (profile v) b v.val m (stack v b)

def errnoWrite : Access := ⟨none, [], true, 281474976710648, 4⟩
def slotRead : Access := ⟨none, [], false, (profile v).input.base.index, 4⟩

/-- Main's last expression is the call. Only the driver's errno annotation
is below the reader return frame. The read, when present, stays above it. -/
def caller : State :=
  ⟨.value (value v b),
   if b then [.annotations [slotRead v], .annotations [errnoWrite]] else [.annotations [errnoWrite]],
   (bodyResult v b m).memory⟩

def beforeHalt : State :=
  ⟨.value (value v b), [.annotations (if b then [slotRead v, errnoWrite] else [errnoWrite])],
    (bodyResult v b m).memory⟩

def halted : State := ⟨.halt (.defined (value v b)), [], (bodyResult v b m).memory⟩

def suffix : List Label :=
  if b then [.tau, .tau, .terminal (.defined (value v b))]
  else [.tau, .terminal (.defined (value v b))]

end Return

open Return

/-- The same entry, body run and tagged witness as in Execution. The exact
LTS suffix retains the terminal label, which the memory projection erases. -/
structure Completion (v : Signed) (b : Bool) (s : State) (ls : Labels) (env : Env)
    (m : Mem.Concrete.State) : Prop extends Execution v b s ls env m where
  pop : Step (file v b) ls (bodyResult v b m) .tau (caller v b m)
  merge : if b then Step (file v b) ls (caller v b m) .tau (beforeHalt v b m)
    else caller v b m = beforeHalt v b m
  terminal : Step (file v b) ls (beforeHalt v b m) (.terminal (.defined (value v b))) (halted v b m)
  tail : (lts (file v b) ls).MTr (bodyResult v b m) (suffix v b) (halted v b m)
  noMemory : MemoryTrace.events (suffix v b) = []
  run : MemoryTrace.Run (file v b) ls s
    (["Create", "Store", "Create", "Store"] ++ if b then ["Load"] else []) (halted v b m)
  stopped : ∀ a t, ¬ Step (file v b) ls (halted v b m) a t

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Installed
