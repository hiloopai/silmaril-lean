module

public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns

open Standard Object

/-- The ordinary field and memory calls used by the two return slices. -/
structure Calls where
  present : Object → Object
  accessed : Object → Object
  setAccessed : Object → Object
  read : Object → Object → Object
  write : Object → Object → Object → Object

def pageFault : Object :=
  .symbol ((Symbol.ofName? ⟨"X86ISA", "PAGE-FAULT"⟩).get (by decide))

def markAccessed (calls : Calls) (address entry state : Object) : Object :=
  if (calls.accessed entry).equal (integer 0) = nil then state
  else calls.write address (calls.setAccessed entry) state

/-- Return from the selected PML4 fault arm using the permission result's value and state. -/
def faultReturn (calls : Calls) (entry address marking result : Object) : Object :=
  let state := (integer 2).mvNth result
  let presentInMarkingView := if marking = nil then nil else (calls.present entry).equal (integer 1)
  let finalState := if presentInMarkingView = nil then state else markAccessed calls address entry state
  .ofList [pageFault, (integer 1).mvNth result, finalState]

/-- Reread the entry from the PDPT result's state, then construct the source result. -/
def finish (calls : Calls) (address marking result : Object) : Object :=
  let state := (integer 2).mvNth result
  let entry := calls.read address state
  let finalState := if marking = nil then state else markAccessed calls address entry state
  let flag := (integer 0).mvNth result
  if flag = nil then .ofList [nil, (integer 1).mvNth result, finalState]
  else .ofList [flag, integer 0, finalState]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns
