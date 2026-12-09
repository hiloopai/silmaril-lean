module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk

open Standard Object Translated Status

def readerOperations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "MARKING-VIEW"⟩ markingView,
   AppView.unary ⟨"X86ISA", "MARKING-VIEW$A"⟩ markingView,
   (⟨"X86ISA", "XR"⟩, ⟨3, fun args => persistentRead (args 0) (args 1) (args 2)⟩)]

def preludeOperations (calls : Calls) (resume : Pml4EntryFields.Call 4) : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "APP-VIEW"⟩ appView,
   AppView.unary ⟨"COMMON-LISP", "NOT"⟩ logicalNot,
   AppView.binary ⟨"ACL2", "LOGHEAD$INLINE"⟩ loghead,
   AppView.binary ⟨"ACL2", "LOGEXT"⟩ Rip.logext,
   (⟨"BITOPS", "PART-INSTALL-WIDTH-LOW$INLINE"⟩,
     ⟨4, fun args => partInstallWidthLow (args 0) (args 1) (args 2) (args 3)⟩),
   AppView.binary ⟨"X86ISA", "PML4-TABLE-ENTRY-ADDR$INLINE"⟩ calls.entryAddress,
   AppView.binary ⟨"X86ISA", "RM-LOW-64"⟩ PhysicalRead.read64,
   (⟨"ACL2", "PML4-AFTER-MARKING"⟩, ⟨4, resume⟩)] ++ readerOperations

def eval (ops : List (Name × AppView.Operation)) (scope : List Name) (body : Raw)
    (h : (lower (AppView.signatureOf ops) scope body).isSome = true)
    (args : Fin scope.length → Object) : Object :=
  ((lower (AppView.signatureOf ops) scope body).get h).eval (AppView.interpretationOf ops) args

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk
