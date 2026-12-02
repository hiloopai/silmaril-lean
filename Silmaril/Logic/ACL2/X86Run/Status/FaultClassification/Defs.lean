module

public import Silmaril.Logic.ACL2.Standard.FixedLayout.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.EnvironmentDefs
public import Silmaril.Logic.ACL2.X86Run.Status.RecordDefs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.FaultClassification

open Standard Object

def pageTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "PAGE-FAULT"⟩).get (by decide))

def interruptTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "INTERRUPT"⟩).get (by decide))

/-- The pinned page-fault record has a 64-bit unsigned code and a 48-bit signed address. -/
def page (record : Object) : Bool :=
  record.trueListp &&
    (decide (record.spineLength = 3) &&
      (decide (record.car = pageTag) &&
        (unsignedByteP 64 record.cdr.car && Environment.signedByteP 48 record.cdr.cdr.car)))

/-- The pinned general-interrupt record has an 8-bit unsigned vector. -/
def interrupt (record : Object) : Bool :=
  record.trueListp &&
    (decide (record.spineLength = 2) &&
      (decide (record.car = interruptTag) && unsignedByteP 8 record.cdr.car))

end Silmaril.Logic.ACL2.X86Run.Status.FaultClassification
