module

public import Silmaril.Logic.ACL2.X86Run.Status.AppView.Check
public import Silmaril.Logic.ACL2.X86Run.WithStep.AddIp.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult.Source

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult

open Standard Object Translated Status

def nonCanonicalTag : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "NON-CANONICAL-ADDRESS"⟩).get (by decide))

/-- The final 64-bit branch consumes the already computed candidate address. -/
def finish (address : Object) : Object :=
  if AddIp.canonical address = nil then
    ofList [ofList [nonCanonicalTag, address], integer 0]
  else ofList [nil, address]

def operations : List (Name × AppView.Operation) :=
  [AppView.unary ⟨"X86ISA", "CANONICAL-ADDRESS-P$INLINE"⟩ AddIp.canonical]

def evalFinish (address : Object) : Object :=
  ((lower (AppView.signatureOf operations) Source.finishFormals Source.finish).get
    (by decide)).eval (AppView.interpretationOf operations) (fun _ => address)

end Silmaril.Logic.ACL2.X86Run.WithStep.CanonicalResult
