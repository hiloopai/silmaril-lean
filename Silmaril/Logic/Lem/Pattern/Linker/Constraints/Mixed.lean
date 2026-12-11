module

public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Check
public import Silmaril.Logic.Lem.Elaboration.Code.Claims

/-! # Joint constraints across local bindings, matches and overloaded arms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Constraints
open Core Elaboration
open Inference.Pattern (arrow encode rigid)
variable {n : Nat} {w : World} {obs : @Observations w.types}

/-- A signature can constrain neighbouring arms without justifying any
dictionary application. Require even hidden instantiations to be closed. -/
structure Shape.Closed (st : Shape n) where
  subst : Inference.Subst (@Inference.Head.arity n)
  principal : Inference.Principal subst st.equations
  closed : ∀ i < st.next, (subst i).vars = []

/-- Existence and uniqueness on exactly the allocated interval.
Assignments to unrelated metavariables remain unrestricted. -/
def Shape.Determined (st : Shape n) : Prop :=
  (∃ μ, Inference.Solves μ st.equations) ∧ ∀ μ σ, Inference.Solves μ st.equations →
    Inference.Solves σ st.equations → ∀ i < st.next, μ i = σ i

def Shape.solveClosed (st : Shape n) : Option st.Closed :=
  match h : Inference.solve st.equations with
  | none => none
  | some μ =>
    if ok : ∀ i ∈ List.range st.next, (μ i).vars = [] then
      some ⟨μ, Inference.solve_principal h, fun i hi => ok i (List.mem_range.mpr hi)⟩
    else none

variable (R : @Resolver w.types obs _ w.runtime n) (ns : Namespace)

abbrev CheckAt (n : Nat) := Bindings n → Surface.Expr → TypeExpr n → Collect n Unit

/-- Allocate one scope per row. Even after a wildcard, visit every
pattern and collect the constraints of its original body. -/
def mixedArms (go : CheckAt n) (outer : Bindings n) (rows : Expression.Rows)
    (a b : TypeExpr n) : Collect n Unit := do
  guard (!rows.isEmpty)
  for (p, e) in rows do
    let bs ← visitWith R ns true (outer.map Prod.fst) p a
    guard (bs.map Prod.fst).Nodup
    go (bs ++ outer) e b

/-- Ordinary subtrees use the common source-signature resolver. An
overloaded numeral supplies no equation about its carrier. Never guess
a default instance, or carry a term from the signature world into Core. -/
def constrainMixed : Nat → CheckAt n
  | 0, _, _, _ => failure
  | fuel+1, l, e, b => do
    let go := constrainMixed fuel
    match e.val with
    | .paren v | .block v => go l v b
    | .lit lit@(.unit) | .lit lit@(.char ..) | .lit lit@(.str ..) =>
      let _ := w.types
      let some t := literalType? R lit | failure
      unify b (encode rigid t)
    | .typed v ty =>
      let _ := w.types
      let some t := R.annotation? ty | failure
      unify b (encode rigid t)
      go l v b
    | .app f x =>
      let a ← fresh
      go l f (arrow a b)
      go l x a
    | .list xs =>
      let item ← fresh
      unify b (sequence item)
      for x in xs do go l x item
    | .tuple xs =>
      guard (2 ≤ xs.length)
      let ts ← xs.mapM fun x => do
        let a ← fresh
        go l x a
        return a
      let some t := product ts | failure
      unify b t
    | .lambda (p :: ps) body =>
      let a ← fresh
      let r ← fresh
      unify b (arrow a r)
      mixedArms R ns go l [(p, curry ps body)] a r
    | .ite c x y =>
      go l c (encode rigid .bool)
      go l x b
      go l y b
    | .cases (some src) rows =>
      let a ← fresh
      go l src a
      mixedArms R ns go l rows a b
    | .letIn binding body =>
      let (p, src) := Expression.localBinding R binding
      let a ← fresh
      go l src a
      mixedArms R ns go l [(p, body)] a b
    | .cases none rows =>
      let a ← fresh
      let r ← fresh
      unify b (arrow a r)
      mixedArms R ns go l rows a r
    | _ =>
      let some u := matrixHint w ns (l.map Prod.fst) (fuel + 1) e | failure
      let st ← get
      let g := Inference.generate (context l) st.next u
      set (Shape.mk g.next ((g.type, b) :: g.constraints ++ st.equations))

/-- Infer both sides of a local match or function. Rigid enclosing
types and every available hint constrain the same two variables. -/
def mixedHints (l : Locals n) (rows : Expression.Rows) (src : Option Surface.Expr)
    (a b : Option (Ty n)) : Option (Ty n × Ty n) := do
  let outer := l.map fun (x, t) => (x, encode rigid t)
  let go := fun bs e => constrainMixed R ns (4 * e.span.stop.offset + 1) bs e
  let problem : Collect n Unit := do
    if let some ty := a then unify input (encode rigid ty)
    if let some ty := b then unify result (encode rigid ty)
    if let some e := src then go outer e input
    mixedArms R ns go outer rows input result
  let (_, st) ← problem {next := 2}
  let sol ← st.solveClosed
  return (← known (sol.subst 0), ← known (sol.subst 1))

/-- Consider matches and destructuring local bindings. Leave ordinary
lets alone unless their continuation needs pattern inference. -/
def patternedBody (e : Surface.Expr) : Bool :=
  match e with
  | ⟨_, .paren e⟩ | ⟨_, .block e⟩ | ⟨_, .typed e _⟩ => patternedBody e
  | ⟨_, .cases ..⟩ => true
  | ⟨_, .letIn b body⟩ =>
    Annotation.patternedLocal b.head || needsPattern ns (Expression.localBinding R b).1 || patternedBody body
  | _ => false
termination_by sizeOf e

/-- Preserve both the fresh-variable interval and the entire arrow,
including unused parameters. -/
def mixedProblem (l : Locals n) (params : List Surface.Pattern) (body : Surface.Expr) :
    Option (TypeExpr n × Shape n) := do
  let outer := l.map fun (x, a) => (x, encode rigid a)
  let ((ts, bs), st) ← arguments (params.map (visitWith R ns true (l.map Prod.fst))) {next := 1}
  guard (bs.map Prod.fst).Nodup
  let (_, st) ← constrainMixed R ns (4 * body.span.stop.offset + 1) (bs ++ outer) body (.var 0) st
  return (ts.foldr arrow (.var 0), st)

/-- Local bindings must determine every variable without quantifying any. -/
def mixedType (l : Locals n) (params : List Surface.Pattern) (body : Surface.Expr) :
    Option (Ty n) := do
  guard (patternedBody R ns body)
  let (a, st) ← mixedProblem R ns l params body
  let sol ← st.solveClosed
  known (a.subst sol.subst)

def proposeWithSignatures (R : @Resolver w.types obs _ w.runtime 0) (ns : Namespace)
    (e : Surface.Expr) : Option Scheme := do
  let (formals, rhs) := Annotation.formals e.val
  let patterned := Annotation.patternBody formals rhs
  let scheme ← propose R ns e <|> do
    let (ps, body) := match e.val with
      | .lambda ps body => (ps, body)
      | _ => ([], e)
    -- Do not infer free parameters across an intervening local binder.
    if !patterned && !(ps.any (needsPattern ns)) then
      return ⟨0, ← mixedType R ns [] ps body⟩
    let (a, st) ← mixedProblem R ns [] ps body
    -- Mixed arms contribute equations only. There are no resolved
    -- subtrees to install. Generalize with the same visibility check
    -- as ordinary arms and check the source again at this scheme.
    let table : Table w ns 0 [] := ⟨[], rfl, st.next⟩
    table.generalize st.equations a
  -- An annotated proposal cannot carry grouping keys. Decline it
  -- here so the original source-level arity diagnostic survives.
  if patterned && !(Annotation.Source.node e.val).isEmpty then
    guard (TupleShape.clear scheme.body)
  return scheme

end Silmaril.Logic.Lem.Pattern.Linker.Constraints
