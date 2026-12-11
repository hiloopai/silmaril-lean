module

public import Silmaril.Logic.Lem.Numeric.Adapter.Determination
public import Silmaril.Logic.Lem.Classes.Adapter.Grouped

/-! # Propagating an annotated result through sized constructor and function calls -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration (Frame Namespace components simple)

variable {m l : Nat}

/-- Peel just the applied domains, retaining an arrow-valued result. -/
def splitArrow : (n : Nat) → (a : Ty m l) →
    Option {v : List (Ty m l) × Ty m l // v.1.length = n ∧ v.1.foldr Ty.arr v.2 = a}
  | 0, a => some ⟨([], a), rfl, rfl⟩
  | n+1, .arr a b => do
    let ⟨(ds, r), len, eq⟩ ← splitArrow n b
    return ⟨(a :: ds, r), congrArg Nat.succ len, congrArg (Ty.arr a) eq⟩
  | _, _ => none

/-- Collect domain hints only along unshadowed, canonical family spines.
A binder or an unknown form is opaque: never look inside a different
lexical scope for a parameter with the same spelling. -/
def domainsFrom (w : Frame) (ns : Namespace) (ps : Source.Params) (names : List String) :
    Nat → Surface.Expr → ps.Ty → Option (List (String × ps.Ty))
  | 0, _, _ => none
  | fuel+1, e, a => do
    let go := domainsFrom w ns ps names fuel
    match e.val with
    | .paren x | .block x | .typed x _ => go x a
    | .ite c t f => return (← go c .bool) ++ (← go t a) ++ (← go f a)
    | .vector xs =>
      let (elem, _) ← a.vector?
      return (← xs.mapM (go · elem)).flatten
    | _ =>
      let some ⟨(p, xs), _⟩ := Classes.Adapter.spine e.val | return []
      if names.contains p.root.val then
        if p.rest.isEmpty && xs.isEmpty then return [(p.root.val, a)]
        else return []
      let key ← (ns.resolve e.span (components p)).toOption
      let some f := w.familyAt key.val | return []
      let ⟨(ds, r), _⟩ ← splitArrow xs.length f.scheme.body
      let u ← determine? f.scheme [] r a e.span
      return (← (xs.zip ds).mapM fun (x, d) => go x (d.subst u.types u.sizes)).flatten

def resultAnnotation : Surface.ExprNode → Option (Surface.Expr × Surface.Ty)
  | .typed e t => some (e, t)
  | .paren e | .block e => resultAnnotation e.val
  | _ => none

/-- A fallback for unsigned functions with named parameters and an
explicit result. Only the arrow crosses the proposal boundary. -/
def fromResult? (w : Frame) (ns : Namespace) (ps : Source.Params) (fuel : Nat)
    (rhs : Surface.Expr) : Option ps.Ty := do
  let .lambda pats body := rhs.val | none
  let params ← pats.mapM simple
  guard (params.any fun p => p.2.isNone)
  let (e, t) ← resultAnnotation body.val
  let ⟨b, _⟩ ← (Source.lowerTypeIn ns ps fuel t).toOption
  let found ← domainsFrom w ns ps (params.map (·.1.val)) fuel e b
  let ds ← params.mapM fun (x, ann) => match ann with
    | none => found.lookup x.val
    | some t => (Source.lowerTypeIn ns ps fuel t).toOption.map Subtype.val
  let a := ds.foldr Ty.arr b
  guard (TupleShape.clear (a.erase (fun _ => 0)))
  return a

end Silmaril.Logic.Lem.Numeric.Adapter
