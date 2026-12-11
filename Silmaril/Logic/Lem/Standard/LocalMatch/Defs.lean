module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Signature

/-! # Monotype proposals for local pattern functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.LocalMatch

open Core Elaboration Pattern.Linker.Constraints
open Inference.Pattern (arrow encode rigid)

variable {w : World} {obs : @Pattern.Observations w.types}
    (R : @Pattern.Resolver w.types obs _ w.runtime 0) (ns : Namespace)
    (fields : Datatype.Adapter.Prepared)

/-- The field domain belongs to the old scope. Each restriction adds
one fresh element type shared by the domain and the predicate. -/
def arm : Nat → CheckAt 0
  | 0, _, _, _ => failure
  | k+1, bs, src, t => do
    let go := arm k
    let names := bs.map Prod.fst
    if let some p := Datatype.Adapter.projection ns names src.val then
      go bs ⟨src.span, p⟩ t
    else match src.val with
    | .paren e | .block e => go bs e t
    | .field e f =>
      let some sig := fields.fieldScheme? ns f | failure
      let a ← fresh
      unify (arrow a t) (Inference.instantiate sig (← reserve sig.arity))
      go bs e a
    | .cases (some scrutinee) rows =>
      let a ← fresh
      go bs scrutinee a
      mixedArms R ns go bs rows a t
    | .quant all (b :: rest) body =>
      let some (kind, name, domain) := Restriction.read ns b | failure
      let a ← fresh
      unify t (encode rigid .bool)
      go bs domain (encode (fun _ : Fin 1 => a) (kind.domain (.param 0)))
      let tail := if rest.isEmpty then body else ⟨src.span, .quant all rest body⟩
      go ((name.val, a) :: bs) tail t
    | _ => constrainMixed R ns (k+1) bs src t

/-- Only claim local functions or restricted quantifiers with a match.
Ordinary definitions and existing principal inference keep priority. -/
def candidate : Surface.ExprNode → Bool
  | .letIn b _ =>
    ((bindingRhs b).map fun (_, f) =>
      let (qs, body) := Annotation.formals f.val
      !qs.isEmpty && (body matches .cases (some _) _)).getD false
  | .quant _ _ body => (cases? body).isSome
  | _ => false

/-- All parameters, the scrutinee, every arm and the local use
share one constraint problem. Only the outer arrow survives solving. -/
def problem (rhs : Surface.Expr) : Option (Pattern.Linker.Constraints.Shape 0) := do
  let (ps, body) := Annotation.formals rhs.val
  guard (!ps.isEmpty && candidate body)
  let go := arm R ns fields (4 * rhs.span.stop.offset + 1)
  let collect : Collect 0 Unit := do
    let (outer, ls) ← arguments (ps.map (visitWith R ns true []))
    guard (ls.map Prod.fst).Nodup
    let t ← fresh
    if let .letIn b next := body then
      let some (x, f) := bindingRhs b | failure
      guard (ns.constructorAt [x.val]).isNone
      let (qs, matchBody) := Annotation.formals f.val
      let (args, ys) ← arguments (qs.map (visitWith R ns true (ls.map Prod.fst)))
      guard (ys.map Prod.fst).Nodup
      let r ← fresh
      go (ys ++ ls) ⟨f.span, matchBody⟩ r
      go ((x.val, args.foldr arrow r) :: ls) next t
    else go ls ⟨rhs.span, body⟩ t
    unify (.var 0) (outer.foldr arrow t)
  return (← collect {next := 1}).2

def propose (rhs : Surface.Expr) : Option Scheme := do
  let st ← problem R ns fields rhs
  let sol ← st.solveClosed
  return ⟨0, ← known (sol.subst 0)⟩

end Silmaril.Logic.Lem.Standard.LocalMatch
