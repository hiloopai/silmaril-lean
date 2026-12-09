module

public import Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs.Defs
public import Silmaril.Logic.ACL2.Standard.BitUpdate.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

open Standard Object Status

abbrev Read := Object → Object → Object

/-- The helper returns zero when the incoming base is outside its logical domain. -/
def entryAddress (linear base : Object) : Object :=
  if unsignedByteP 52 base && decide (loghead (integer 12) base = integer 0) then
    partInstallWidthLow (partSelectLowHigh linear (integer 39) (integer 47)) base
      (integer 9) (integer 3)
  else integer 0

/-- The PML4 wrapper first keeps the low 52 bits and clears the low page offset. -/
def fixBase (base : Object) : Object :=
  partInstallWidthLow (integer 0) (loghead (integer 52) base) (integer 12) (integer 0)

def readAddress (linear base : Object) : Object :=
  entryAddress (TranslationKeyInputs.fixAddress linear) (fixBase base)

/-- The first read of the system-view arm uses the original state. -/
def readEntry (read : Read) (linear base state : Object) : Object :=
  read (readAddress linear base) state

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress
