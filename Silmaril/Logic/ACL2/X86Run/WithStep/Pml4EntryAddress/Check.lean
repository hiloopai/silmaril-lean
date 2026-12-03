module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress

open Standard Object Translated Status

def operations (read : Read) : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"X86ISA", "RM-LOW-64"⟩ read,
   AppView.binary ⟨"X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE"⟩ entryAddress,
   AppView.binary ⟨"ACL2", "UNSIGNED-BYTE-P"⟩ (fun width value => ofBool (unsignedByteP width.natRank value)),
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"ACL2", "LOGEXT"⟩ Rip.logext,
   (⟨"BITOPS", "PART-SELECT-LOW-HIGH$INLINE"⟩, ⟨3, fun args => partSelectLowHigh (args 0) (args 1) (args 2)⟩),
   (⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩,
     ⟨4, fun args => partInstallWidthLow (args 0) (args 1) (args 2) (args 3)⟩)]

def signature (read : Read) : Signature := AppView.signatureOf (operations read)

def eval (read : Read) (scope : List Name) (body : Raw)
    (h : (lower (signature read) scope body).isSome = true) (args : Fin scope.length → Object) : Object :=
  ((lower (signature read) scope body).get h).eval (AppView.interpretationOf (operations read)) args

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress
