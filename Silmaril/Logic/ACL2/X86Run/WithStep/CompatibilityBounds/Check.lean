module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds.Source
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.LongModeCandidate.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.SegmentInterval.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds

open Standard Object Translated Status

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"X86ISA", "SEG-HIDDEN-BASEI"⟩ segmentBase,
   AppView.binary ⟨"X86ISA", "SEG-HIDDEN-BASEI$A"⟩ segmentBase,
   AppView.binary AddIp.Source.segmentLimitName AddIp.segmentLimit,
   AppView.unary ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->D/B$INLINE"⟩ descriptorDB,
   AppView.unary ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS->E$INLINE"⟩ descriptorE,
   AppView.unary ⟨"X86ISA", "DATA-SEGMENT-DESCRIPTOR-ATTRIBUTESBITS-FIX"⟩ (loghead (integer 16)),
   AppView.binary OperationMode.Source.msrName OperationMode.msr,
   (⟨"X86ISA", "SEGMENT-BASE-AND-BOUNDS$INLINE"⟩, ⟨3, fun args => bounds (args 0) (args 1) (args 2)⟩)] ++
    AddressSize.operations ++ SegmentInterval.operations

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw) (h : (lower signature scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.WithStep.CompatibilityBounds
