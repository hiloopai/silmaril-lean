module

public import Silmaril.Logic.Lem.Numeric.Adapter.Determination
public import Silmaril.Logic.Lem.Classes.Adapter.Grouped

/-! # Inferring domains through sized constructor and function calls -/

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

/-- A named operand is visible only at its unqualified local spelling.
Ascriptions are read in the namespace of the declaration. -/
def operandType? (ns : Namespace) (ps : Source.Params) (params : List (String × Option ps.Ty))
    (fuel : Nat) : Surface.ExprNode → Option ps.Ty
  | .paren x | .block x => operandType? ns ps params fuel x.val
  | .typed _ t => (Source.lowerTypeIn ns ps fuel t).toOption.map Subtype.val
  | .ident ⟨x, []⟩ => (params.lookup x.val).join
  | _ => none

/-- Collect domain hints only along unshadowed, canonical family spines.
Local binders and unknown forms are opaque. The expected result may be
absent when annotated operands alone determine the whole instance.
These are carrier proposals. The original operand boundaries are
checked by the subsequent source application rule. -/
def domainsWith (w : Frame) (ns : Namespace) (ps : Source.Params) (params : List (String × Option ps.Ty)) :
    Nat → Surface.Expr → Option ps.Ty → Option (ps.Ty × List (String × ps.Ty))
  | 0, _, _ => none
  | fuel+1, e, expected => do
    let go := domainsWith w ns ps params fuel
    let hints := fun x a => (go x (some a)).map Prod.snd
    match e.val with
    | .paren x | .block x => go x expected
    | .typed x _ => go x (expected <|> operandType? ns ps params fuel e.val)
    | .ite c t f =>
      let (a, ts) ← go t expected
      return (a, (← hints c .bool) ++ ts ++ (← hints f a))
    | .tuple (x :: y :: xs) =>
      let some (.prod a b) := expected | none
      let tail := if xs.isEmpty then y else ⟨e.span, .tuple (y :: xs)⟩
      return (.prod a b, (← hints x a) ++ (← hints tail b))
    | .vector xs =>
      let a ← expected
      let (elem, _) ← a.vector?
      return (a, (← xs.mapM (hints · elem)).flatten)
    | _ =>
      let some ⟨(p, xs), _⟩ := Classes.Adapter.spine e.val | return (← expected, [])
      if (params.lookup p.root.val).isSome then
        let a ← expected
        if p.rest.isEmpty && xs.isEmpty then return (a, [(p.root.val, a)])
        else return (a, [])
      let key ← (ns.resolve e.span (components p)).toOption
      let some f := w.familyAt key.val | return (← expected, [])
      let ⟨(ds, r), _⟩ ← splitArrow xs.length f.scheme.body
      let args := xs.map fun x => operandType? ns ps params fuel x.val
      let obs := observe f.scheme.body ⟨args, expected⟩
      let ⟨u, _⟩ ← byPivots? f.scheme [] obs e.span
      let found ← (xs.zip ds).mapM fun (x, d) => hints x (d.subst u.types u.sizes)
      return (expected.getD (r.subst u.types u.sizes), found.flatten)

/-- Result-only hints when the caller has no operand annotations. -/
def domainsFrom (w : Frame) (ns : Namespace) (ps : Source.Params) (names : List String)
    (fuel : Nat) (e : Surface.Expr) (a : ps.Ty) : Option (List (String × ps.Ty)) :=
  (domainsWith w ns ps (names.map (·, none)) fuel e (some a)).map Prod.snd

def resultAnnotation : Surface.ExprNode → Option (Surface.Expr × Surface.Ty)
  | .typed e t => some (e, t)
  | .paren e | .block e => resultAnnotation e.val
  | _ => none

/-- Propose an arrow from the declared or uniquely inferred result
and named parameters. Only the arrow crosses the proposal boundary. -/
def fromResult? (w : Frame) (ns : Namespace) (ps : Source.Params) (fuel : Nat)
    (rhs : Surface.Expr) : Option ps.Ty := do
  let .lambda pats body := rhs.val | none
  let params ← pats.mapM simple
  guard (params.any fun p => p.2.isNone)
  let known ← params.mapM fun (x, ann) => do
    let ty ← ann.mapM fun t => (Source.lowerTypeIn ns ps fuel t).toOption.map Subtype.val
    return (x.val, ty)
  let (b, found) ← match resultAnnotation body.val with
    | none => domainsWith w ns ps known fuel body none
    | some (e, t) => do
      let ⟨a, _⟩ ← (Source.lowerTypeIn ns ps fuel t).toOption
      domainsWith w ns ps known fuel e (some a)
  let ds ← known.mapM fun (x, ann) => ann <|> found.lookup x
  let a := ds.foldr Ty.arr b
  guard (TupleShape.Symbolic.allowed false a)
  return a

end Silmaril.Logic.Lem.Numeric.Adapter
