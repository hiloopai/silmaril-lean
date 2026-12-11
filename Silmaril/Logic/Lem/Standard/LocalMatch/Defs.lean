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

/-- Consider local matches, quantified matches and matches on a field.
Ordinary definitions and existing principal inference keep priority. -/
def candidate : Surface.ExprNode → Bool
  | .letIn b _ =>
    ((bindingRhs b).map fun (_, f) =>
      let (qs, body) := Annotation.formals f.val
      !qs.isEmpty && (body matches .cases (some _) _)).getD false
  | .quant _ _ body => (cases? body).isSome
  | .cases (some src) _ =>
    let (ps, node) := Annotation.formals src.val
    ps.isEmpty && ((node matches .ident ⟨_, _ :: _⟩) || (node matches .field ..))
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
    -- A dotted name may denote a qualified global. Ask the same prefix
    -- resolver used by the checker, in the scope of the actual formals.
    if let .cases (some src) _ := body then
      let node := (Annotation.formals src.val).2
      guard ((node matches .field ..) || (Datatype.Adapter.projection ns (ls.map Prod.fst) node).isSome)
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

/-- Extract only the literal and product/list structure of a result.
In particular no local name crosses a let binder. -/
def resultPattern (e : Surface.Expr) : Surface.Pattern :=
  match e with
  | ⟨_, .paren x⟩ | ⟨_, .block x⟩ | ⟨_, .letIn _ x⟩ => resultPattern x
  | ⟨s, .lit v⟩ => ⟨s, .lit v⟩
  | ⟨s, .tuple xs⟩ => ⟨s, .tuple (xs.map resultPattern)⟩
  | ⟨s, .list xs⟩ => ⟨s, .list (xs.map resultPattern)⟩
  | ⟨s, _⟩ => ⟨s, .wild⟩
termination_by sizeOf e

/-- A literal in an unused component or a returned collection may have
escaped the projection constraints. Specialize the proposed arrow with
the same literal views as the pattern checker. Slot zero is the result,
followed by the fresh scheme instance and then the pattern variables. -/
def refineLiterals (e : Surface.Expr) (s : Scheme) : Option Scheme := do
  let (ps, body) := Annotation.formals e.val
  let ((ts, ls), st) ← arguments (ps.map (visitWith R ns true [])) {next := s.arity + 1}
  guard (ls.map Prod.fst).Nodup
  let (_, st) ← visitWith R ns true [] (resultPattern ⟨e.span, body⟩) (.var 0) st
  let a := Inference.instantiate s 1
  let μ ← Inference.solve ((a, ts.foldr arrow (.var 0)) :: st.equations)
  return Inference.Pattern.scheme (a.subst μ)

end Silmaril.Logic.Lem.Standard.LocalMatch
