module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.EcoProjection.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement

open Cat (Env vertices)
open GuardBinding.Semantics.Decision (wireName)

abbrev V := Fin Branch.Rows

def observed (c : CatSource.Capture) (t : Table) (key : String) (a b : V) : Option Bool := do
  let row ← c.find key a.val b.val
  let .bool bit ← strict t c.rf.ast row.term | none
  some bit

def guard (t : Table) (a : V) : Option Bool := do
  let .bool bit ← t.get (wireName "guard!162") (eventVec a.val) | none
  some bit

def compare {n : Nat} (c : CatSource.Capture) (t : Table) (e : V ≃ Fin n) (localEnv : Env n) : Bool :=
  let vs := vertices Branch.Rows
  (vs.all fun a => guard t a == some (localEnv.active (e a))) &&
  (vs.all fun a => vs.all fun b => !(localEnv.active (e a) && localEnv.active (e b)) ||
    (observed c t "rf-map" a b == some (localEnv.baseRel .rf (e a) (e b)) &&
     observed c t "co-map" a b == some (localEnv.baseRel .co (e a) (e b))))

variable {tc : TypedBranch.Capture} {o : Observations} {first : Nat} {u : Upstream} {es : List Emission}
  {k : Certificate tc o first u es} {d : Dependencies.Capture} {g : GuardBinding.Capture}
  {sa : Dependencies.StaticActivity k d g} {m : MemoryAssertions.Capture} {rf : ExactRf.Capture}

/-- Compare the strictly observed installed primitive maps with a separately
supplied local environment through its Event equivalence. Only active pairs
are compared; activity is checked at every Event, including the inactive arm. -/
def check {n : Nat} (l : ExactRf.Linked sa m rf) (c : CatSource.Capture) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (s : Slice) (i : Inputs) (t : Table) (e : V ≃ Fin n)
    (localEnv : Env n) : Bool :=
  EcoProjection.check l c en it s i && (Admission.check s en it i).any (· == t) &&
  compare c t e localEnv

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.PrimitiveAgreement
