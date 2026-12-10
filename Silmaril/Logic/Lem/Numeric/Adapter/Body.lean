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

structure Body (w : Frame) (families : Key → Option (Family w.frag)) (ns : Namespace)
    (rhs : Surface.Expr) (spec : Option (Namespace × Surface.Scheme)) where
  sig : Source.Signature
  profile : Profile rhs sig spec
  inhabited : ∃ ν, Satisfies sig.scheme.ranges ν
  checked : Source.CheckedIn (resolution w families ns sig) [] rhs.val sig.scheme.body

def checkBody (w : Frame) (families : Key → Option (Family w.frag)) (ns : Namespace)
    (rhs : Surface.Expr) (spec : Option (Namespace × Surface.Scheme)) (fuel : Nat) :
    Check (Body w families ns rhs spec) := do
  let formation : Check {sig // Profile rhs sig spec} := match spec with
    | none => infer w families ns rhs fuel
    | some (scope, ty) => Source.signatureIn scope fuel ty
  let sig ← formation
  let some ⟨ν, ok⟩ := witness? sig.val.scheme.ranges
    | reject rhs.span "no witness for numeric constraints"
  let term ← Source.checkIn (resolve w families ns sig.val) fuel rhs
  return ⟨sig.val, sig.property, ⟨ν, ok⟩, term⟩

end Silmaril.Logic.Lem.Numeric.Adapter
