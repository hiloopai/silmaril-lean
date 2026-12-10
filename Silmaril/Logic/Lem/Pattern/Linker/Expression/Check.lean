module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Thms

/-! # Pattern expression steps using the linker's recursive checker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration
open Expression (Rows packed)

variable {w : World} {ns : Namespace} {ps : List String} {obs : @Observations w.types}
  (R : @Resolver w.types obs _ w.runtime ps.length) (go : Recur w ns ps) (l : Locals ps.length)
  {e : Surface.ExprNode}

def rowDomain (rows : Rows) : Option (Ty ps.length) :=
  rows.findSome? fun row => domain? R (fun _ => none) row.1

def checkInput (src : Surface.Expr) (rows : Rows) (h : Input R e src rows)
    (span : Surface.Span) (resultHint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  let ⟨⟨a, u⟩, ok⟩ ← recur go l src (rowDomain R rows)
  let r ← Expression.resultType R (lower go) l a rows span resultHint
  let m ← Expression.admit R l a r (Expression.expect (lower go) r) rows span
  return ⟨r, m.atInput u, _, denotes_input h u m, by
    simpa only [List.forall_mem_cons] using And.intro ok (bodies_checked go m)⟩

def parameterTypes (rows : Rows) (p : Surface.Pattern) (qs : List Surface.Pattern)
    (hint : Option (Ty ps.length)) : Check (Ctx ps.length (qs.length+1) × Option (Ty ps.length)) :=
  match qs, hint with
  | [], none =>
    match rowDomain R rows with
    | some a => pure (Fin.cases a Fin.elim0, none)
    | none => Expression.domains R [p] none
  | qs, hint => Expression.domains R (p :: qs) hint

def checkParameters (p : Surface.Pattern) (qs : List Surface.Pattern) (rows : Rows)
    (h : Parameters e (qs.length+1) rows) (span : Surface.Span) (hint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  let (ts, result) ← parameterTypes R rows p qs hint
  let r ← Expression.resultType R (lower go) l (packed ts) rows span result
  let m ← Expression.admit R l (packed ts) r (Expression.expect (lower go) r) rows span
  return ⟨_, m.curried, _, denotes_parameters h m, bodies_checked go m⟩

def checkNode (span : Surface.Span) (hint : Option (Ty ps.length)) :
    (e : Surface.ExprNode) → Check (ResultStep R ns l e)
  | .cases (some x) rows => checkInput R go l x rows (.cases ..) span hint
  | .letIn b rhs =>
    let val := Expression.localBinding R b
    checkInput R go l val.2 [(val.1, rhs)] (.letIn b rhs) span hint
  | .cases none ((p, rhs) :: rows) =>
    checkParameters R go l p [] ((p, rhs) :: rows) (.cases _) span hint
  | .lambda (p :: qs) rhs =>
    checkParameters R go l p qs [(Expression.params p qs, rhs)] (.lambda ..) span hint
  | _ => reject span "expected a nonempty pattern expression"

def needsPattern (ns : Namespace) (p : Surface.Pattern) : Bool :=
  match simple p with
  | none => true
  | some (x, _) => (ns.constructorAt [x.val]).isSome

/-- Leave ordinary variable binders to the principal source checker. -/
def reserved (ns : Namespace) : Surface.ExprNode → Bool
  | .cases .. => true
  | .lambda qs _ => qs.any (needsPattern ns)
  | .letIn b _ =>
    match b.head with
    | .value p => needsPattern ns p
    | .function x _ => (ns.constructorAt [x.val]).isSome
  | _ => false

end Silmaril.Logic.Lem.Pattern.Linker
