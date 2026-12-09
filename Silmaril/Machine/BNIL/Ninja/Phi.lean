module

public import Silmaril.Machine.BNIL.Ninja.Scalar

@[expose] public section

namespace Silmaril.Machine.BNIL.Ninja

/-- Phi names refer only to source slots. This excludes temporaries allocated
for loads, including those on incoming loop edges. -/
def phisSafe (scratch : Nat → Bool) (locals : Nat) (phis : List Phi) : Bool :=
  let valid i := i < locals && !scratch i
  phis.all fun phi => valid phi.dst && phi.incoming.all fun edge => valid edge.2

/-- Select an edge in the entry snapshot. A present but undefined source
slot contributes an undefined value, which can be copied without reading it. -/
def selectPhi (prev : Option Nat) (v : Vars) (phi : Phi) :
    Except String (Nat × Option UInt64) := do
  let some pred := prev | throw "entry phi"
  let some (_, src) := phi.incoming.find? (·.1 == pred) | throw "missing phi edge"
  let some value := v[src]? | throw "unknown phi source"
  return (phi.dst, value)

/-- Evaluate all incoming operands before publishing any destination. -/
def merge (prev : Option Nat) (v : Vars) (phis : List Phi) : Except String Vars := do
  let copies ← phis.mapM (selectPhi prev v)
  return copies.foldl (fun acc (dst, x) => acc.set! dst x) v

end Silmaril.Machine.BNIL.Ninja
