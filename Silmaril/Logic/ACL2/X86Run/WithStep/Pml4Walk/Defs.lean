module

public import Silmaril.Logic.ACL2.Standard.BitUpdate.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.PeripheralWrite.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.PhysicalRead.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk

open Standard Object Status

def markingViewKey : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "MARKING-VIEW"⟩).get (by decide))

def markingView (state : Object) : Object := persistentRead markingViewKey nil state

/-- The PML4 logical calls whose bindings are supplied at this layer. -/
structure Calls where
  entryAddress : Object → Object → Object
  present : Object → Object
  accessed : Object → Object
  setAccessed : Object → Object
  permission : Pml4EntryFields.Call 15
  pdpt : Pml4EntryFields.Call 14

/-- The entry helper receives the normalized inputs supplied by `prelude`. -/
def logicalCalls (permission : Pml4EntryFields.Call 15) (pdpt : Pml4EntryFields.Call 14) : Calls :=
  ⟨Pml4EntryAddress.entryAddress, Pml4Marking.present, Pml4Marking.accessed,
    Pml4Marking.setAccessed, permission, pdpt⟩

def returnCalls (calls : Calls) : Pml4Returns.Calls :=
  ⟨calls.present, calls.accessed, calls.setAccessed, PhysicalRead.read64, PeripheralWrite.write64⟩

/-- The original view split and bindings through MARKING-VIEW?. -/
def prelude (calls : Calls) (resume : Pml4EntryFields.Call 4)
    (linear base state : Object) : Object :=
  if (appView state).logicalNot = nil then .ofList [truth, integer 0, state]
  else
    let linear := TranslationKeyInputs.fixAddress linear
    let base := partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0)
    let address := calls.entryAddress linear base
    let entry := PhysicalRead.read64 address state
    resume ![linear, address, entry, markingView state]

def continuation (calls : Calls) (linear address entry marking state : Object)
    (ctrl : Pml4EntryFields.Control) : Object :=
  let result := Pml4EntryFields.permission calls.permission linear entry state ctrl
  let returns := returnCalls calls
  Pml4EntryFields.advance (fun args => Pml4Returns.finish returns address marking (calls.pdpt args))
    linear entry result (Pml4Returns.faultReturn returns entry address marking result) ctrl

/-- The logical pipeline through the two return paths and the supplied calls. -/
def walk (calls : Calls) (linear base state : Object) (ctrl : Pml4EntryFields.Control) : Object :=
  prelude calls (fun args => continuation calls (args 0) (args 1) (args 2) (args 3) state ctrl) linear base state

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk
