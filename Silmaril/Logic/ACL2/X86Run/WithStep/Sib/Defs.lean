module

public import Silmaril.Logic.ACL2.Standard.FixedWidth.Defs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Sib

open Standard Object

def predicateName : Name := ⟨"X86ISA", "X86-DECODE-SIB-P"⟩

def fixByte (byte : Object) : Object := loghead (integer 8) byte

def modField (byte : Object) : Object := fixedWidthProjection 8 2 6 byte

def rmField (byte : Object) : Object := fixedWidthProjection 8 3 0 byte

/-- The logical predicate uses ACL2 truth and the two fixed-width ModR/M fields. -/
def predicate (byte address16 : Object) : Object :=
  if address16.logicalNot = nil then nil
  else if (rmField byte).eql (integer 4) = nil then nil
  else ((modField byte).eql (integer 3)).logicalNot

end Silmaril.Logic.ACL2.X86Run.WithStep.Sib
