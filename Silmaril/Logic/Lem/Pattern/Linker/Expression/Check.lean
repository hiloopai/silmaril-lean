module

public import Silmaril.Logic.Lem.Pattern.Linker.Expression.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Constraints.Mixed
public import Silmaril.Logic.Lem.Pattern.Linker.Keys.Local.Defs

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
  -- An offset suggests nat without knowing the scrutinee's carrier.
  -- Respect a written type before passing that suggestion to the formals.
  let hints := inputHints src (if a matches .nat then (ascribed src).getD a else a)
  collect (domainWith? R (constructorDomain? R ns ls) (List.lookup · hints)) params
where
  ascribed : Surface.Expr → Option (Ty ps.length)
    | ⟨_, .paren e⟩ | ⟨_, .block e⟩ => ascribed e
    | ⟨_, .typed _ ty⟩ => letI := w.types; R.annotation? ty
    | _ => none
  termination_by e => sizeOf e
  collect (suggest : Surface.Pattern → Option (Ty ps.length)) :
      (qs : List Surface.Pattern) → Option (Ctx ps.length qs.length)
    | [] => some Fin.elim0
    | p :: qs => do return Fin.cases (← suggest p) (← collect suggest qs)

def resultTypeWith (body : Surface.Pattern → Recur w ns ps) (a : Ty ps.length) (rows : Rows) (span : Surface.Span)
    (hint : Option (Ty ps.length)) : Check (Ty ps.length) :=
  match Expression.resultTypeWith R (fun p => lower (body p)) l a rows span hint with
  | .ok r => .ok r
  | .error err =>
    let mixed := fun () => (Constraints.mixedHints R ns l rows none (some a) hint).map Prod.snd
    match (Constraints.resultHint R ns l a rows).orElse mixed with
    | some r => .ok r
    | none =>
      -- A later RHS can resolve an overloaded first RHS. Its local
      -- scope does not escape, and the Core type alone must determine
      -- the grouping. Admission still checks all original rows.
      let later := rows.tail.findSome? fun row => do
        let r ← (Expression.resultTypeWith R (fun p => lower (body p)) l a [row] span none).toOption
        guard (TupleShape.clear r)
        return r
      match later with
      | some r => .ok r
      | none => .error err

def resultType (a : Ty ps.length) (rows : Rows) (span : Surface.Span)
    (hint : Option (Ty ps.length)) : Check (Ty ps.length) :=
  resultTypeWith R l (fun _ => go) a rows span hint

/-- Common input inference, shape checks and row-specific recursive callbacks.
The caller chooses a coverage policy after this step. -/
def withInput {β : Type} (keys : Option (Keys.Context w ns ps)) (src : Surface.Expr) (rows : Rows)
    (span : Surface.Span) (resultHint : Option (Ty ps.length))
    (finish : (a r : Ty ps.length) → (u : Term w.frag l.ctx a) →
      Justified w ns (child (ps := ps) l src u) → (Surface.Pattern → Recur w ns ps) → Check β) :
    Check β := do
  for (p, _) in rows do checkRowShape p src
  let domain := rowDomain R rows (constructorDomain? R ns (l.map Prod.fst))
  let ⟨⟨a, u⟩, ok⟩ ← match recur go l src domain with
    | .ok v => pure v
    | .error err =>
      -- An overloaded RHS can be outside ordinary inference even
      -- when the scrutinee has a unique monotype on its own.
      let mono := fun () => parameterHint w ns (src.span.stop.offset + 1) _ (scope l).val src
      let mixed := fun () => (Constraints.mixedHints R ns l rows (some src) none resultHint).map Prod.fst
      match ((Constraints.inputHint R ns l src rows resultHint).orElse mono).orElse mixed with
      | some a =>
        -- Do not erase conflicting groups by retrying at a common
        -- Core type, for example on a list of flat and nested triples.
        if keys.any (fun c => (c.inputKey src a).isNone) then .error err
        else recur go l src (some a)
      | none => .error err
  let choose := keys.elim (fun _ => go) (fun c => c.input R src a)
  let r ← resultTypeWith R l choose a rows span resultHint
  finish a r u ok choose

/-- Both routes to an input check the original arms and use the same
coverage condition. -/
def admitInput (src : Surface.Expr) (rows : Rows) (h : Input R e src rows)
    (span : Surface.Span) (a r : Ty ps.length) (u : Term w.frag l.ctx a)
    (ok : Justified w ns (child (ps := ps) l src u)) (choose : Surface.Pattern → Recur w ns ps) :
    Check (ResultStep R ns l e) := do
  let m ← Expression.admitWith R l a r (fun p => Expression.expect (lower (choose p)) r) rows span
  return ⟨r, m.atInput u, _, denotes_input h u m, by
    simpa only [List.forall_mem_cons] using And.intro ok (bodies_checkedWith choose m)⟩

def checkInputWith (keys : Option (Keys.Context w ns ps)) (src : Surface.Expr) (rows : Rows) (h : Input R e src rows)
    (span : Surface.Span) (resultHint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) :=
  withInput R go l keys src rows span resultHint (admitInput R l src rows h span)

def checkInput (src : Surface.Expr) (rows : Rows) (h : Input R e src rows)
    (span : Surface.Span) (resultHint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) :=
  checkInputWith R go l none src rows h span resultHint

def parameterTypes (rows : Rows) (p : Surface.Pattern) (qs : List Surface.Pattern)
    (hint : Option (Ty ps.length)) (ctor : Surface.Path → Nat → Option (Ty ps.length) := fun _ _ => none) :
    Check (Ctx ps.length (qs.length+1) × Option (Ty ps.length)) :=
  match qs, hint with
  | [], none =>
    match rowDomain R rows ctor with
    | some a => pure (Fin.cases a Fin.elim0, none)
    | none => Expression.domains R [p] none
  | qs, hint => Expression.domains R (p :: qs) hint

def checkAtWith (keys : Option (Keys.Context w ns ps)) {k : Nat} (ts : Ctx ps.length (k+1)) (rows : Rows)
    (h : Parameters e (k+1) rows) (span : Surface.Span) (result : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  let choose := keys.elim (fun _ => go) (fun c => c.parameters R (k+1) (packed ts) rows)
  let r ← resultTypeWith R l choose (packed ts) rows span result
  let m ← Expression.admitWith R l (packed ts) r (fun p => Expression.expect (lower (choose p)) r) rows span
  return ⟨_, m.curried, _, denotes_parameters h m, bodies_checkedWith choose m⟩

def checkAt {k : Nat} (ts : Ctx ps.length (k+1)) (rows : Rows)
    (h : Parameters e (k+1) rows) (span : Surface.Span) (result : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) :=
  checkAtWith R go l none ts rows h span result

def inferParameters (p : Surface.Pattern) (qs : List Surface.Pattern) (rows : Rows)
    (hint : Option (Ty ps.length)) : Check (Ctx ps.length (qs.length+1) × Option (Ty ps.length)) :=
  match parameterTypes R rows p qs hint (constructorDomain? R ns (l.map Prod.fst)) with
    | .ok v => pure v
    | .error err =>
      if hint.isSome then .error err
      else
        let mixed := fun () => do
          guard qs.isEmpty
          let (a, b) ← Constraints.mixedHints R ns l rows none none none
          return Ty.arr a b
        let ordinary := (Constraints.parameterType R ns l (qs.length + 1) rows).bind Constraints.known
        match ordinary.orElse mixed with
        | some a => Expression.domains R (p :: qs) (some a)
        | none => .error err

def checkParametersWith (keys : Option (Keys.Context w ns ps))
    (p : Surface.Pattern) (qs : List Surface.Pattern) (rows : Rows)
    (h : Parameters e (qs.length+1) rows) (span : Surface.Span) (hint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) := do
  let (ts, result) ← inferParameters (ns := ns) R l p qs rows hint
  checkAtWith R go l keys ts rows h span result

def checkParameters (p : Surface.Pattern) (qs : List Surface.Pattern) (rows : Rows)
    (h : Parameters e (qs.length+1) rows) (span : Surface.Span) (hint : Option (Ty ps.length)) :
    Check (ResultStep R ns l e) :=
  checkParametersWith R go l none p qs rows h span hint

/-- Decline a simple lambda without a complete proposal so other components
and the ordinary checker retain their own inference paths. -/
def guidedWith? (keys : Option (Keys.Context w ns ps)) (span : Surface.Span) :
    (node : Surface.ExprNode) → Option (Check (ResultStep R ns l node))
  | .lambda (p :: qs) rhs => do
    guard ((p :: qs).any fun q => (Expression.annotated R q).isNone)
    let rows := [(Expression.params p qs, rhs)]
    if let some ts := matchDomains? R ns (l.map Prod.fst) (p :: qs) rhs then
      return checkAtWith R go l keys ts rows (.lambda ..) span none
    let ty ← Constraints.mixedType R ns l (p :: qs) rhs
    return checkParametersWith R go l keys p qs rows (.lambda ..) span (some ty)
  | _ => none

def guided? (span : Surface.Span) : (node : Surface.ExprNode) → Option (Check (ResultStep R ns l node)) :=
  guidedWith? R go l none span

/-- An immediately supplied local function can take its missing key from
the consumer's original arrow. Recheck both original children with that
key, even when the consumer returns a Boolean. -/
def suppliedFunction? (c : Keys.Context w ns ps) (span : Surface.Span)
    (b : Surface.Binding Surface.Expr) (body : Surface.Expr) (a r : Ty ps.length) :
    Option (Check (ResultStep R ns l (.letIn b body))) := do
  let v := Expression.localBinding R b
  let p := v.1
  let src := v.2
  guard (!TupleShape.clear a && (c.inputKey src a).isNone)
  let (x, none) ← simple p | none
  guard (c.binder R x)
  let out ← c.expected.elim (Shape.recover r) (Shape.keyAt r)
  let k ← c.functionKey? x.val a src body out
  let guided : Recur w ns ps := fun xs Γ e hint =>
    c.go xs Γ (c.keys.forward (ls := c.names) xs Γ) e hint (some k.val.val)
  return do
    checkRowShape p src
    let ⟨⟨t,u⟩, ok⟩ ← recur guided l src (some a)
    unless t = a do reject src.span "incompatible local function type"
    admitInput R l src [(p,body)] (.letIn b body) span t r u ok (c.body R (some k.val.val) (some out.val))

/-- Only guide local functions with missing parameter types. Solve the
initializer and its uses together, then recheck both in their original
scopes. An indeterminate solve leaves the ordinary let checker in charge. -/
def localFunctionWith? (keys : Option (Keys.Context w ns ps)) (span : Surface.Span)
    (hint : Option (Ty ps.length)) : (node : Surface.ExprNode) → Option (Check (ResultStep R ns l node))
  | .letIn b body => do
    let v := Expression.localBinding R b
    let .lambda params _ := v.2.val | none
    guard (params.any fun p => (Expression.annotated R p).isNone)
    let (a, r) ← Constraints.mixedHints R ns l [(v.1, body)] (some v.2) none hint
    match checkInputWith R go l keys v.2 [(v.1, body)] (.letIn b body) span (some r) with
    | .ok u => return .ok u
    | .error err => return (keys.bind (fun c => suppliedFunction? R l c span b body a r)).getD (.error err)
  | _ => none

def checkNodeWith (keys : Option (Keys.Context w ns ps)) (span : Surface.Span) (hint : Option (Ty ps.length)) :
    (e : Surface.ExprNode) → Check (ResultStep R ns l e)
  | .cases (some x) rows => checkInputWith R go l keys x rows (.cases ..) span hint
  | .letIn b rhs =>
    let val := Expression.localBinding R b
    checkInputWith R go l keys val.2 [(val.1, rhs)] (.letIn b rhs) span hint
  | .cases none ((p, rhs) :: rows) =>
    checkParametersWith R go l keys p [] ((p, rhs) :: rows) (.cases _) span hint
  | .lambda (p :: qs) rhs =>
    checkParametersWith R go l keys p qs [(Expression.params p qs, rhs)] (.lambda ..) span hint
  | _ => reject span "expected a nonempty pattern expression"

def checkNode (span : Surface.Span) (hint : Option (Ty ps.length)) :
    (e : Surface.ExprNode) → Check (ResultStep R ns l e) :=
  checkNodeWith R go l none span hint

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
