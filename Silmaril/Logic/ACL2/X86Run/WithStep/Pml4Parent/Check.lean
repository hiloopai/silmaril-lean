module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent.Structural
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent

open Standard Object Status Translated

def operations (calls : Pml4Walk.Calls) : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "APP-VIEW"⟩ appView,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ logicalNot,
   AppView.binary ⟨"ACL2", "LOGEXT"⟩ Rip.logext,
   (⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩,
     ⟨4, fun args => partInstallWidthLow (args 0) (args 1) (args 2) (args 3)⟩),
   AppView.binary ⟨"X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE"⟩ calls.entryAddress] ++
  Pml4Walk.readerOperations ++ Pml4EntryFields.operations calls.permission calls.pdpt ++
  Pml4Returns.operations (Pml4Walk.returnCalls calls)

def signature (calls : Pml4Walk.Calls) : Signature := AppView.signatureOf (operations calls)

def interpretation (calls : Pml4Walk.Calls) : Interpretation (signature calls) :=
  AppView.interpretationOf (operations calls)

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Parent
