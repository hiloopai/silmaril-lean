module

public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Defs
public import Silmaril.Logic.ACL2.Standard.BitSelection.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.Timestamp

open Standard Object

def field : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "TIME-STAMP-COUNTER"⟩).get (by decide))

def read (state : Object) : Object := persistentRead field nil state

/-- The field stores natural numbers and omits the zero default from its sparse entries. -/
def write (value state : Object) : Object :=
  InhibitWriter.setRecord (recordPrimitives fieldRules Tlb.recordFields)
    (.cons field nil) (integer 0) value.nfix state

def narrow (value : Object) : Object := loghead (integer 64) value

/-- The read, increment, narrow and store phase within the non-application branch. -/
def advance (state : Object) : Object :=
  write (narrow ((integer 1).binaryAdd (read state))) state

end Silmaril.Logic.ACL2.X86Run.Status.Timestamp
