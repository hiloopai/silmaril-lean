module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch

open Preexec PreexecCat Cat

/-- Direct specified read pair, independent of a solver. -/
def Shape.canonicalValues (s : Shape) : ReadValues :=
  let old := s.global.sourceDecl.shape.literal
  ⟨old, if old == s.body.compare then s.body.yesValue else s.body.noValue⟩

def canonicalChoices (taken : Bool) : WitnessSmt.Choices Rows :=
  ⟨fun i => if i == ReadSite.guard.index then 1 else
    if i == ReadSite.result.index then (if taken then 3 else 4) else i,
    fun i => i.val⟩

def Shape.canonicalWitness (s : Shape) : WitnessSmt.Choices Rows :=
  canonicalChoices (s.body.taken s.canonicalValues)

/-- Structural pairs expressed in row order, before activity masking. -/
def poRows : List (Fin Rows × Fin Rows) := [(1,5),(1,4),(1,3),(1,2),(4,5),(3,5),(2,5),(2,4),(2,3)]
def ctrlRows : List (Fin Rows × Fin Rows) := [(2,4),(2,3)]

def rowEvent (t : ThreadId) (i : Fin Rows) : ConcreteRC11.Event :=
  let row := Row.ofIndex i
  ⟨if row == .initial then .initial else .ordinary t, row.form⟩

def rowActive (taken : Bool) (i : Fin Rows) : Bool :=
  match Row.ofIndex i with
  | .yes => taken | .no => !taken | _ => true

/-- CAT-only data. Value checks are proved on the actual source payloads,
not supplied by this template. -/
def canonicalFixed (taken : Bool) : WitnessSmt.Fixed Rows :=
  ⟨rowEvent 0, rowActive taken, fun _ _ => true,
    ⟨fun _ => false, fun _ _ => false, fun _ => false, fun _ => none, fun _ _ => false⟩,
    fun r a b => match r with
      | .po => poRows.contains (a,b) | .ctrl => ctrlRows.contains (a,b) | _ => false⟩

def canonicalEnv (taken : Bool) : Env Rows := (canonicalFixed taken).env (canonicalChoices taken)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.Branch
