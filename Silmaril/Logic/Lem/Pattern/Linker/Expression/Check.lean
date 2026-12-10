module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check

/-! # Pattern expression steps using the linker's recursive checker -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration
open Expression (Rows packed)

variable {w : World} {ns : Namespace} {ps : List String} {obs : @Observations w.types}
  (R : @Resolver w.types obs _ w.runtime ps.length) (go : Recur w ns ps) (l : Locals ps.length)
  {e : Surface.ExprNode}

def rowDomain (rows : Rows) (ctor : Surface.Path → Nat → Option (Ty ps.length) := fun _ _ => none) :
    Option (Ty ps.length) :=
  rows.findSome? fun row => domainWith? R ctor (fun _ => none) row.1

/-- Look through transparent wrappers only. In particular, do not take a
constraint from under an intervening binder which might shadow a parameter. -/
def matchBody? (rhs : Surface.Expr) : Option (Surface.Expr × Rows) :=
  match rhs with
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ | ⟨_, .typed e _⟩ => matchBody? e
  | ⟨_, .cases (some src) rows⟩ => some (src, rows)
  | _ => none
termination_by sizeOf rhs

/-- Distribute a known input type along the right spine of a tuple
scrutinee. Preserve explicit grouping and identify parameters by name. -/
def inputHints {n : Nat} (src : Surface.Expr) (a : Ty n) : Locals n :=
  match src with
  | ⟨_, .ident ⟨x, []⟩⟩ => [(x.val, a)]
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ | ⟨_, .typed e _⟩ => inputHints e a
  | ⟨_, .tuple xs⟩ => tuple (xs.map inputHints) a
  | _ => []
termination_by sizeOf src
where
  tuple : List (Ty n → Locals n) → Ty n → Locals n
    | [x], t => x t
    | x :: y :: xs, .prod t u => x t ++ tuple (y :: xs) u
    | _, _ => []

/-- A complete monomorphic proposal for a lambda whose body is a match.
No synthetic source annotation or premise enters the lowering judgment. -/
def matchDomains? (ns : Namespace) (ls : List String) (params : List Surface.Pattern)
    (rhs : Surface.Expr) : Option (Ctx ps.length params.length) := do
  let (src, rows) ← matchBody? rhs
  let shadowed := params.flatMap (names ns) ++ ls
  let a ← rowDomain R rows (constructorDomain? R ns shadowed)
  let hints := inputHints src a
  collect (domainWith? R (constructorDomain? R ns ls) (List.lookup · hints)) params
where
  collect (suggest : Surface.Pattern → Option (Ty ps.length)) :
      (qs : List Surface.Pattern) → Option (Ctx ps.length qs.length)
    | [] => some Fin.elim0
    | p :: qs => do return Fin.cases (← suggest p) (← collect suggest qs)

def resultType (a : Ty ps.length) (rows : Rows) (span : Surface.Span)
    (hint : Option (Ty ps.length)) : Check (Ty ps.length) :=
  match Expression.resultType R (lower go) l a rows span hint with
  | .ok r => .ok r
  | .error err =>
    match Constraints.resultHint R ns l a rows with
    | some r => .ok r
    | none => .error err

def checkInput (src : Surface.Expr) (rows : Rows) (h : Input R e src rows)
    (span : Surface.Span) (resultHint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  for (p, _) in rows do checkRowShape p src
  let domain := rowDomain R rows (constructorDomain? R ns (l.map Prod.fst))
  let ⟨⟨a, u⟩, ok⟩ ← match recur go l src domain with
    | .ok v => pure v
    | .error err =>
      match Constraints.inputHint R ns l src rows resultHint with
      | some a => recur go l src (some a)
      | none => .error err
  let r ← resultType R go l a rows span resultHint
  let m ← Expression.admit R l a r (Expression.expect (lower go) r) rows span
  return ⟨r, m.atInput u, _, denotes_input h u m, by
    simpa only [List.forall_mem_cons] using And.intro ok (bodies_checked go m)⟩

def parameterTypes (rows : Rows) (p : Surface.Pattern) (qs : List Surface.Pattern)
    (hint : Option (Ty ps.length)) (ctor : Surface.Path → Nat → Option (Ty ps.length) := fun _ _ => none) :
    Check (Ctx ps.length (qs.length+1) × Option (Ty ps.length)) :=
  match qs, hint with
  | [], none =>
    match rowDomain R rows ctor with
    | some a => pure (Fin.cases a Fin.elim0, none)
    | none => Expression.domains R [p] none
  | qs, hint => Expression.domains R (p :: qs) hint

def checkAt {k : Nat} (ts : Ctx ps.length (k+1)) (rows : Rows)
    (h : Parameters e (k+1) rows) (span : Surface.Span) (result : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  let r ← resultType R go l (packed ts) rows span result
  let m ← Expression.admit R l (packed ts) r (Expression.expect (lower go) r) rows span
  return ⟨_, m.curried, _, denotes_parameters h m, bodies_checked go m⟩

def checkParameters (p : Surface.Pattern) (qs : List Surface.Pattern) (rows : Rows)
    (h : Parameters e (qs.length+1) rows) (span : Surface.Span) (hint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  let (ts, result) ← match parameterTypes R rows p qs hint (constructorDomain? R ns (l.map Prod.fst)) with
    | .ok v => pure v
    | .error err =>
      if hint.isSome then .error err
      else match (Constraints.parameterType R ns l (qs.length + 1) rows).bind Constraints.known with
        | some a => Expression.domains R (p :: qs) (some a)
        | none => .error err
  checkAt R go l ts rows h span result

/-- Decline a simple lambda without a complete proposal so other components
and the ordinary checker retain their own inference paths. -/
def guided? (span : Surface.Span) : (node : Surface.ExprNode) → Option (Check (ResultStep R ns l node))
  | .lambda (p :: qs) rhs => do
    guard ((p :: qs).any fun q => (Expression.annotated R q).isNone)
    let ts ← matchDomains? R ns (l.map Prod.fst) (p :: qs) rhs
    return checkAt R go l ts [(Expression.params p qs, rhs)] (.lambda ..) span none
  | _ => none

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
