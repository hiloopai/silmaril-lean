module

public import Silmaril.Logic.Lem.Numeric.Adapter.Annotation
public import Silmaril.Logic.Lem.Numeric.Adapter.Batch

/-! # Body obligations for symbolic declarations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter

open Elaboration (Frame Key Namespace Check reject)

/-- A specification retains its lexical scope. Generalization in its
absence must check all assignments, with no unstated constraints. -/
def Profile (rhs : Surface.Expr) (sig : Source.Signature) : Option (Namespace × Surface.Scheme) → Prop
  | some (ns, s) => Source.SpecifiesIn ns s sig
  | none => sig.params = freeParams rhs ∧ sig.scheme.ranges = []

structure Body (w : Frame) (ns : Namespace)
    (rhs : Surface.Expr) (spec : Option (Namespace × Surface.Scheme)) where
  sig : Source.Signature
  profile : Profile rhs sig spec
  inhabited : ∃ ν, Satisfies sig.scheme.ranges ν
  checked : Source.CheckedIn (resolution w ns sig) [] rhs.val sig.scheme.body

def checkBody (w : Frame) (ns : Namespace)
    (rhs : Surface.Expr) (spec : Option (Namespace × Surface.Scheme)) (fuel : Nat)
    (reserved : Surface.Path → Bool := fun _ => false) (nums : Numerals w ns := .absent) :
    Check (Body w ns rhs spec) := do
  let formation : Check {sig // Profile rhs sig spec} := match spec with
    | none => infer w ns rhs fuel nums
    | some (scope, ty) => Source.signatureIn scope fuel ty
  let sig ← formation
  let some ⟨ν, ok⟩ := witness? sig.val.scheme.ranges
    | reject rhs.span "no witness for numeric constraints"
  let term ← Source.checkIn (resolveGuarded w ns sig.val reserved) fuel rhs (hints w ns sig.val nums ν spec.isNone)
  return ⟨sig.val, sig.property, ⟨ν, ok⟩, term⟩

end Silmaril.Logic.Lem.Numeric.Adapter
