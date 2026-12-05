module

public import Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Defs
public import Silmaril.Logic.ACL2.X86Run.Status.TlbWriter.Source
public import Silmaril.Logic.ACL2.X86Run.Status.InhibitWriter.Check

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.Status.TlbWriter

open Standard Object Translated

/-- The public writer reaches this extension only at the certified TLB key. -/
def selectedFix (field value : Object) : Object :=
  if field = Tlb.layout.marker then fix value else InhibitWriter.selectedFix field value

def operations : List (Name × AppView.Operation) :=
  [AppView.binary ⟨"X86ISA", "!TLB$A"⟩ write,
   AppView.unary ⟨"X86ISA", "TLB-FIX"⟩ fix,
   AppView.unary ⟨"X86ISA", "TLBP"⟩ (fun value => ofBool (Tlb.tlbP value))] ++
     InhibitWriter.operations selectedFix

def signature : Signature := AppView.signatureOf operations

def eval (scope : List Name) (body : Raw)
    (h : (lower signature scope body).isSome = true) (args : Fin scope.length → Object) : Object :=
  ((lower signature scope body).get h).eval (AppView.interpretationOf operations) args

end Silmaril.Logic.ACL2.X86Run.Status.TlbWriter
