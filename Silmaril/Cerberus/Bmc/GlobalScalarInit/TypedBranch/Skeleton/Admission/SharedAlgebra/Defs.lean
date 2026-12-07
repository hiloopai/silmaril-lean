module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.DecisionBinds.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.OrdinaryVerdicts.Reverse.JointWindow.Defs

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra

open ExactRf.Semantics (Value evalWith)

abbrev Algebra := PointerSupport.Semantics.Algebra Value

/-- One interpretation: take the first defined application, falling back
on the second. Dispatch does not depend on the receipt or root. -/
def merge (first fallback : Algebra) : Algebra := fun op name sort args =>
  (first op name sort args).orElse (fun _ => fallback op name sort args)

/-- CAT supplies its defined applications, rather than accepting arbitrary
scalar defaults for those coordinates. Scalar compatibility is checked below. -/
def apply (scalar : ReturnJoin.Valuation) (cat : OrdinaryVerdicts.Reverse.Extension) : Algebra :=
  merge (OrdinaryVerdicts.Reverse.algebra cat) (ReturnJoin.apply scalar)

/-- Replay a typed application only if its candidate denotation agrees
with the source denotation. Successful replay checks the whole DAG path,
not just equality at the final Boolean or return value. -/
def agreement (source candidate : Algebra) : Algebra := fun op name sort args => do
  let v ← source op name sort args
  if candidate op name sort args == some v then some v else none

def compatible (source candidate : Algebra) (a : MemoryAssertions.Capture) (fuel term : Nat) : Bool :=
  (evalWith (agreement source candidate) a fuel term).isSome

def checkScalar (w : ReturnJoin.Valuation) (x : OrdinaryVerdicts.Reverse.Extension)
    (s : Slice) (r : ReturnJoin.Slice) : Bool :=
  let ok := fun ast ref => compatible (ReturnJoin.apply w) (apply w x) ast 56 ref
  ((DecisionBinds.ordinals ++ StoreBinds.ordinals).all fun i =>
    (atSlot s i).any (fun q => ok s.ast q.term)) &&
  (r.slots.all fun q => ok r.ast q.installed) && ok r.ast r.original

open OrdinaryVerdicts.Reverse in
/-- Truth at the attached scalar roots and at all three CAT windows in the
same algebra. The original return is evaluated, not treated as an assertion. -/
structure Holds (a : Algebra) (s : Slice) (r : ReturnJoin.Slice) (en : Enumerator.Capture)
    (it : Enumerator.Iteration) (g : GuardBinding.Capture) (payload : WritePayload.Capture)
    (tid race release : ClockJoint.Slice) : Prop where
  decisions : ∀ i ∈ DecisionBinds.ordinals, ∃ q, atSlot s i = some q ∧
    DecisionBinds.attached s en it g i q = true ∧ evalWith a s.ast 56 q.term = some (.bool true)
  stores : ∀ p ∈ payload.producers, ∃ q, atSlot s (93 + p.slot) = some q ∧
    StoreBinds.attached s en it payload p q = true ∧ evalWith a s.ast 56 q.term = some (.bool true)
  prefixRoots : ∀ q ∈ r.slots, evalWith a r.ast 56 q.installed = some (.bool true)
  returned : evalWith a r.ast 56 r.original = some (.loadedInt (.specified 23))
  cat : ∀ q ∈ JointWindow.roots tid race release, evalWith a q.ast 56 q.term = some (.bool true)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.SharedAlgebra
