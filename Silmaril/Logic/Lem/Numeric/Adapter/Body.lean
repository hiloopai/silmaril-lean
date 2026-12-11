module

public import Silmaril.Logic.Lem.Numeric.Adapter.Annotation
public import Silmaril.Logic.Lem.Numeric.Adapter.Batch
public import Silmaril.Logic.Lem.Numeric.Adapter.Forward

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
  inhabited : ∃ ν, Satisfies sig.scheme.ranges ν
  term : sig.scheme.Body w.frag
  lowers : (Profile rhs sig spec ∧ (spec = none → (freeParams rhs).sizes ≠ []) ∧
      Source.LowersIn (resolution w ns sig) [] rhs.val term) ∨
    (spec = none ∧ ∃ u : Forward w ns rhs.val sig, term = u.ref.expr)

theorem Body.specifies {w ns rhs spec scope ty} (b : Body w ns rhs spec)
    (h : spec = some (scope, ty)) : Source.SpecifiesIn scope ty b.sig := by
  rcases b.lowers with ⟨p, _⟩ | ⟨no, _⟩
  · simpa only [h, Profile] using p
  · cases no.symm.trans h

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
  if symbolic : spec = none → (freeParams rhs).sizes ≠ [] then
    return ⟨sig.val, ⟨ν, ok⟩, term.term, .inl ⟨sig.property, symbolic, term.lowers⟩⟩
  else reject rhs.span "no numeric parameters to generalize"

/-- An unsigned forwarding definition keeps all ranges and must still
have an admitted assignment. Any specification takes precedence. -/
def checkDefinition (w : Elaboration.World) (ns : Namespace) (rhs : Surface.Expr)
    (spec : Option (Namespace × Surface.Scheme)) (fuel : Nat)
    (reserved : Surface.Path → Bool) (nums : Numerals w.frame ns) : Check (Body w.frame ns rhs spec) :=
  match spec with
  | some s => checkBody w.frame ns rhs (some s) fuel reserved nums
  | none =>
    let inheritProfile := fun (name : ForwardName ns rhs.val) => do
      -- The datatype policy reserves sized constructors for typed lookup.
      if reserved name.path && ns.constructorAt (Elaboration.components name.path) != some name.key then
        reject rhs.span "reserved numeric reference"
      let ⟨⟨sig, u⟩, _⟩ ← forwarding w name (freeParams rhs) fuel
      let some ⟨ν, ok⟩ := witness? sig.scheme.ranges
        | reject rhs.span "no witness for forwarded numeric constraints"
      return (⟨sig, ⟨ν, ok⟩, u.ref.expr, .inr ⟨rfl, u, rfl⟩⟩ : Body w.frame ns rhs none)
    match forwardName ns rhs.val with
    | none => checkBody w.frame ns rhs none fuel reserved nums
    | some name =>
      if name.annotation.isNone then inheritProfile name
      else match checkBody w.frame ns rhs none fuel reserved nums with
        | .ok b => .ok b
        | .error err => (inheritProfile name).mapError fun _ => err

end Silmaril.Logic.Lem.Numeric.Adapter
