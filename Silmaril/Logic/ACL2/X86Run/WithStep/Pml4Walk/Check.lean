module

public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk.Source
public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryAddress.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4EntryFields.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Marking.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Returns.Check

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

/-- Interpret the bound calls by their certified translated bodies. -/
def sourceCalls (permission : Pml4EntryFields.Call 15) (pdpt : Pml4EntryFields.Call 14) : Calls where
  entryAddress linear base := Pml4EntryAddress.eval PhysicalRead.read64
    Pml4EntryAddress.Source.addressFormals Pml4EntryAddress.Source.address (by rfl) ![linear, base]
  present entry := Pml4Marking.eval Pml4Marking.Source.presentFormals Pml4Marking.Source.present
    (by rfl) ![entry]
  accessed entry := Pml4Marking.eval Pml4Marking.Source.accessedFormals Pml4Marking.Source.accessed
    (by rfl) ![entry]
  setAccessed entry := Pml4Marking.eval Pml4Marking.Source.setAccessedFormals
    Pml4Marking.Source.setAccessed (by rfl) ![entry]
  permission := permission
  pdpt := pdpt

/-- Evaluate the certified projections with the prelude supplying the normalized inputs. -/
def projectedWalk (calls : Calls) (linear base state : Object) (ctrl : Pml4EntryFields.Control) :
    Object :=
  let resume : Pml4EntryFields.Call 4 := fun args =>
    let address := args 1
    let entry := args 2
    let marking := args 3
    let result := Pml4EntryFields.eval calls.permission calls.pdpt
      Pml4EntryFields.Source.permissionFormals Pml4EntryFields.Source.permission (by rfl)
      ![args 0, entry, state, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7]
    let next : Pml4EntryFields.Call 14 := fun nextArgs =>
      Pml4Returns.eval (returnCalls calls) Pml4Returns.Source.finishFormals Pml4Returns.Source.finish
        (by rfl) ![address, marking, calls.pdpt nextArgs]
    let fault := Pml4Returns.eval (returnCalls calls) Pml4Returns.Source.faultFormals
      Pml4Returns.Source.fault (by rfl) ![entry, address, marking, result]
    Pml4EntryFields.eval calls.permission next Pml4EntryFields.Source.nextCallFormals
      Pml4EntryFields.Source.nextCall (by rfl)
      ![args 0, entry, result, fault, ctrl 0, ctrl 1, ctrl 2, ctrl 3, ctrl 4, ctrl 5, ctrl 6, ctrl 7]
  eval (preludeOperations calls resume) Source.preludeFormals Source.prelude
    (by rfl) ![linear, base, state]

end Silmaril.Logic.ACL2.X86Run.WithStep.Pml4Walk
