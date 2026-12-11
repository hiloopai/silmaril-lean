module

public import Silmaril.Logic.Lem.Pattern.Expression.Defs
public import Silmaril.Logic.Lem.Inference.Thms

/-! # Bidirectional checking of parsed Lem expressions with covered patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Expression

open Core
open Elaboration (reject)

variable {I : TypeModel} {O : @Observations I} {n k : Nat} {F : Fragment} {M : Model F}

abbrev Typed (F : Fragment) (l : Locals n) := Σ a, Term F l.ctx a

/-- A recursive invocation. The expected type can guide, but does not replace, checking. -/
abbrev Lower (F : Fragment) (n : Nat) :=
  (l : Locals n) → Surface.Expr → Option (Ty n) → Result (Typed F l)

def expect (go : Lower F n) (r : Ty n) : Resolver.Body F r := fun l rhs => do
  let ⟨a, t⟩ ← go l rhs (some r)
  if h : a = r then return h ▸ t
  else reject rhs.span s!"type mismatch, expected {repr r}, found {repr a}"

variable (C : Context (O := O) M n)

def Context.identifier (l : Locals n) (p : Surface.Path) : Result (Inference.Expr F l.length) := do
  if let some i := l.lookup p.root.val then
    if !p.rest.isEmpty then reject p.root.span "unsupported field projection on local variable"
    return .var i
  let ⟨key, _⟩ ← C.ns.resolve p.root.span (Elaboration.components p)
  let some c := C.lookup key | reject p.root.span s!"no preceding definition of {repr key}"
  return .global c.2

/-- Leave global instances implicit across the entire application, including
constructors for lists and products. Never erase explicit type annotations. -/
def Context.spine (C : Context (O := O) M n) (l : Locals n) : Nat → Surface.Expr → Result (Inference.Expr F l.length)
  | 0, e => reject e.span "expression depth exhausted"
  | k+1, ⟨s, e⟩ => do
    let go := C.spine l k
    match e with
    | .ident p => C.identifier l p
    | .lit (.bool v) => return .bool v
    | .lit (.num _ v) => return .global (C.resolver.data.hom _ (Data.Sym.numeral v))
    | .paren e | .block e => go e
    | .app f x => return .app (← go f) (← go x)
    | .binop x op y => go ⟨s, Elaboration.operatorApp x op y⟩
    | .cons x xs => go ⟨s, Elaboration.operatorApp x ⟨s, "::"⟩ xs⟩
    | .ite b t f =>
      let cond := Inference.Expr.global (C.resolver.data.hom _ Data.Sym.cond)
      return .app (.app (.app cond (← go b)) (← go t)) (← go f)
    | .tuple (p :: q :: ps) =>
      let pair := Inference.Expr.global (C.resolver.data.hom _ Data.Sym.pair)
      let rhs := if ps.isEmpty then q else ⟨s, .tuple (q :: ps)⟩
      return .app (.app pair (← go p)) (← go rhs)
    | .list es =>
      let nil := Inference.Expr.global (C.lists.hom _ Lists.Sym.nil)
      let cons := Inference.Expr.global (C.lists.hom _ Lists.Sym.cons)
      return (← es.mapM go).foldr (fun x xs => .app (.app cons x) xs) nil
    | _ => reject s "expected an application without binders or annotations"

/-- Inference proposes a type only when the entire term is determined. -/
def propose (l : Locals n) (e : Inference.Expr F l.length) (hint : Option (Ty n))
    (span : Surface.Span) : Result (Ty n) :=
  match hint with
    | some a => pure a
    | none => do
      let some p := Inference.infer l.ctx e | reject span "inconsistent application types"
      unless p.residuals.isEmpty do reject span "ambiguous type instance"
      pure (Inference.Pattern.decode Ty.param (fun _ => .bool) p.type)

def inferred (l : Locals n) (e : Inference.Expr F l.length) (hint : Option (Ty n))
    (span : Surface.Span) : Result (Typed F l) := do
  let a ← propose l e hint span
  let some t := Inference.check l.ctx e a | reject span "ambiguous or inconsistent type instance"
  return ⟨a, t⟩

def annotated (R : Resolver M n) (p : Surface.Pattern) : Option (Ty n) :=
  match p with
  | ⟨_, .typed _ ty⟩ => R.annotation? ty
  | ⟨_, .paren q⟩ | ⟨_, .alias q _⟩ => annotated R q
  | _ => none
termination_by sizeOf p

/-- Each domain comes from the signature or an explicit parameter annotation. -/
def domains (R : Resolver M n) : (ps : List Surface.Pattern) → Option (Ty n) →
    Result (Ctx n ps.length × Option (Ty n))
  | [], hint => .ok (Fin.elim0, hint)
  | p :: ps, hint => do
    let (a, rest) ← match hint with
      | some (.arr a b) => pure (a, some b)
      | some _ => reject p.span "more parameters than signature arrows"
      | none =>
        match annotated R p with
        | some a => pure (a, none)
        | none => reject p.span "expected a parameter annotation or arrow signature"
    let (ts, result) ← domains R ps rest
    return (Fin.cases a ts, result)

/-- A single product pattern enforces linearity across all parameters. -/
def params (p : Surface.Pattern) (ps : List Surface.Pattern) : Surface.Pattern :=
  if ps.isEmpty then p else ⟨p.span, .tuple (p :: ps)⟩

def resultTypeWith (R : Resolver M n) (go : Surface.Pattern → Lower F n) (l : Locals n) (a : Ty n)
    (rows : Rows) (span : Surface.Span) (hint : Option (Ty n)) : Result (Ty n) := do
  if let some r := hint then return r
  let (src, rhs) :: _ := rows | reject span "expected a nonempty match"
  let ⟨p, _⟩ ← R.resolve l src a
  return (← go src (p.scope l) rhs none).1

def resultType (R : Resolver M n) (go : Lower F n) (l : Locals n) (a : Ty n)
    (rows : Rows) (span : Surface.Span) (hint : Option (Ty n)) : Result (Ty n) :=
  resultTypeWith R (fun _ => go) l a rows span hint

def matchInput (R : Resolver M n) (go : Lower F n) (l : Locals n)
    (u : Typed F l) (rows : Rows) (span : Surface.Span) (hint : Option (Ty n)) :
    Result (Typed F l) := do
  let r ← resultType R go l u.1 rows span hint
  let m ← admit R l u.1 r (expect go r) rows span
  return ⟨r, m.atInput u.2⟩

def function (R : Resolver M n) (go : Lower F n) (l : Locals n)
    (ts : Ctx n (k+1)) (rows : Rows) (span : Surface.Span) (hint : Option (Ty n)) :
    Result (Typed F l) := do
  let r ← resultType R go l (packed ts) rows span hint
  let m ← admit R l (packed ts) r (expect go r) rows span
  return ⟨Ty.arrows ts r, m.curried⟩

/-- When the function or argument contains a pattern/annotation, pass a
known domain inwards, or infer the argument and check the function. -/
def application (go : Lower F n) (l : Locals n) (f x : Surface.Expr)
    (hint : Option (Ty n)) : Result (Typed F l) :=
  match go l f none with
  | .ok ⟨.arr a b, fn⟩ => do return ⟨b, .app fn (← expect go a l x)⟩
  | .ok _ => reject f.span "applied a non-function"
  | .error e => do
    let some b := hint | .error e
    let ⟨a, arg⟩ ← go l x none
    return ⟨b, .app (← expect go (.arr a b) l f) arg⟩

/-- A local pattern encloses only the continuation. A local function
annotation belongs on the result, under the parameters. -/
def localBinding (R : Resolver M n) (b : Surface.Binding Surface.Expr) : Surface.Pattern × Surface.Expr :=
  let rhs := Elaboration.annotate b.annotation b.body
  match b.head with
  | .value p => (p, rhs)
  | .function name ps =>
    let id : Surface.Path := ⟨name, []⟩
    if (R.head? id).isSome then (⟨name.span, .app id ps⟩, rhs)
    else (⟨name.span, .app id []⟩, Elaboration.curry ps rhs)

def Context.synth (C : Context (O := O) M n) : Nat → Lower F n
  | 0, _, e, _ => reject e.span "expression depth exhausted"
  | fuel+1, l, ⟨s, node⟩, hint =>
    let go := C.synth fuel
    let R := C.resolver
    match node with
    | .cases (some e) rows => do
      let u ← go l e none
      matchInput R go l u rows s hint
    | .cases none rows => do
      let (p, _) :: _ := rows | reject s "expected a nonempty function"
      let (ts, r) ← domains R [p] hint
      function R go l ts rows s r
    | .lambda (p :: ps) e => do
      let (ts, r) ← domains R (p :: ps) hint
      function R go l ts [(params p ps, e)] s r
    | .letIn b e => do
      let p := (localBinding R b).1
      let rhs := (localBinding R b).2
      let u ← go l rhs (annotated R p)
      matchInput R go l u [(p, e)] s hint
    | .paren e | .block e => go l e hint
    | .typed e ty => do
      let some a := R.annotation? ty | reject ty.span "unsupported type annotation"
      return ⟨a, ← expect go a l e⟩
    | .binop x op y => go l ⟨s, Elaboration.operatorApp x op y⟩ hint
    | .cons x xs => go l ⟨s, Elaboration.operatorApp x ⟨s, "::"⟩ xs⟩ hint
    | _ =>
      match C.spine l (fuel+1) ⟨s, node⟩ with
      | .ok e => inferred l e hint s
      | .error err =>
        match node with
        | .app f x => application go l f x hint
        | .ite c t f => do
          let b ← expect go .bool l c
          let ⟨a, yes⟩ ← go l t hint
          return ⟨a, branch R.data b yes (← expect go a l f)⟩
        | .tuple (p :: q :: ps) => do
          let (left, right) := match hint with
            | some (.prod a b) => (some a, some b)
            | _ => (none, none)
          let ⟨a, x⟩ ← go l p left
          let ⟨b, y⟩ ← go l (if ps.isEmpty then q else ⟨s, .tuple (q :: ps)⟩) right
          return ⟨.prod a b, .app (.app ((Data.pair a b).map R.data.hom) x) y⟩
        | .list (e :: es) => do
          let elem := match hint with | some (.list a) => some a | _ => none
          let ⟨a, x⟩ ← go l e elem
          let xs ← expect go (.list a) l ⟨s, .list es⟩
          return ⟨.list a, .app (.app ((Lists.cons a).map C.lists.hom) x) xs⟩
        | _ => .error err

def Context.check (fuel : Nat) (r : Ty n) : Resolver.Body F r := expect (C.synth fuel) r

/-- Handle the linker's already-curried definition jobs and standalone parsed bindings. -/
def Context.binding (fuel : Nat) (b : Surface.Binding Surface.Expr) (r : Ty n) :
    Result (Surface.Name × Closed F r) := do
  let some (name, rhs) := Elaboration.bindingRhs b | reject b.body.span "expected a named definition"
  if let some h := C.resolver.head? ⟨name, []⟩ then
    if h.arity == 0 || (b.head matches .function ..) then
      reject name.span "expected a name, found a constructor pattern"
  return (name, ← C.check fuel r [] rhs)

/-- Keep the result annotation inside the parameters of its own row. -/
def clauseRow (name : String) (arity : Nat) (b : Surface.Binding Surface.Expr) :
    Result (Surface.Pattern × Surface.Expr) := do
  let .function x (p :: ps) := b.head | reject b.body.span "expected a function clause"
  if x.val != name || ps.length + 1 != arity then reject x.span "inconsistent function clauses"
  return (params p ps, Elaboration.annotate b.annotation b.body)

def clauseRows (name : String) (arity : Nat) (bs : List (Surface.Binding Surface.Expr)) : Result Rows :=
  bs.mapM (clauseRow name arity)

/-- Check the ordered clauses of one function. The caller provides the preceding
scope. This does not register the function itself or interpret recursive calls. -/
def Context.clauses (fuel : Nat) (l : Locals n) (name : String) (ts : Ctx n (k+1)) (r : Ty n)
    (bs : List (Surface.Binding Surface.Expr)) : Result (Term F l.ctx (Ty.arrows ts r)) := do
  let b :: _ := bs | reject default "expected function clauses"
  let rows ← clauseRows name (k+1) bs
  let m ← admit C.resolver l (packed ts) r (C.check fuel r) rows b.body.span
  return m.curried

/-- Split the required type at the arity of the first clause. The caller
resolves any recursive references separately, as for `Context.clauses`. -/
def Context.clauseBody (fuel : Nat) (l : Locals n) (name : String) (a : Ty n)
    (bs : List (Surface.Binding Surface.Expr)) :
    Result {t : Term F l.ctx a // ∃ k, ∃ ts : Ctx n (k+1), ∃ r v,
      C.clauses fuel l name ts r bs = .ok v ∧ (⟨a, t⟩ : Typed F l) = ⟨_, v⟩} := do
  let b :: _ := bs | reject default "expected function clauses"
  let .function _ (p :: ps) := b.head | reject b.body.span "expected a function clause"
  let (ts, some r) ← domains C.resolver (p :: ps) (some a)
    | reject b.body.span "missing clause result type"
  if eq : Ty.arrows ts r = a then
    match h : C.clauses fuel l name ts r bs with
    | .error e => .error e
    | .ok v => .ok ⟨eq ▸ v, ps.length, ts, r, v, h, by cases eq; rfl⟩
  else reject b.body.span "clause type mismatch"

end Silmaril.Logic.Lem.Pattern.Expression
