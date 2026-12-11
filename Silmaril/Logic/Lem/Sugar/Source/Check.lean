module

public import Silmaril.Logic.Lem.Sugar.Source.Defs
import Silmaril.Logic.Lem.Inference.Defs

/-! # Checking one higher expression with the surrounding elaborator -/

public section
namespace Silmaril.Logic.Lem.Sugar.Source
open Core Pattern
open Elaboration (reject)

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat} {C : Child F n}

abbrev Recur (C : Child F n) :=
  (l : Locals n) → (src : Surface.Expr) → Option (Ty n) →
    Result (Σ a, {t : Term F l.ctx a // C l src a t})

/-- The original domain or action, before any pattern name enters scope. -/
inductive Input (n : Nat)
  | domain (b : Binder)
  | action (m : Surface.Path) (p : Surface.Pattern) (rhs : Surface.Expr) (whole : Ty n)

/-- The same child judgment holds in every scope. Enter a binder only
after checking its input and resolving the pattern at the payload type. -/
structure Scoped (C : Child F n) (σ : Type) where
  recur : σ → Recur C
  /-- A source position signals a nominal payload whose grouping
  must be checked even if the enclosing carrier has unique grouping. -/
  enter : σ → Input n → Ty n → Locals n → Option Surface.Span → Result σ
  /-- Check a literal or comprehension element, or the last expression
  of a do block, with the enclosing result information. -/
  result : σ → Recur C := recur
  /-- A finite IN display may have its own written set annotation. -/
  display : σ → Surface.Ty → Recur C := fun ctx _ => recur ctx

def Recur.plain (go : Recur C) : Scoped C Unit where
  recur _ := go
  enter _ _ _ _ required := match required with
    | none => .ok ()
    | some s => reject s "unknown tuple grouping of a nominal payload in a binder"

variable (R : Config M n) (go : Recur C) {σ : Type}

private def child (l : Locals n) (src : Surface.Expr) (a : Ty n) :
    Result {t : Term F l.ctx a // C l src a t} := do
  let ⟨b, t⟩ ← go l src (some a)
  if h : b = a then return h ▸ t
  else reject src.span s!"expected {repr a}, found {repr b}"

private def items (l : Locals n) (a : Ty n) : (es : List Surface.Expr) →
    Result {ts : List (Term F l.ctx a) // List.Forall₂ (fun e t => C l e a t) es ts}
  | [] => .ok ⟨[], .nil⟩
  | e :: es => do
    let ⟨t, ht⟩ ← child go l e a
    let ⟨ts, hs⟩ ← items l a es
    return ⟨t :: ts, .cons ht hs⟩

private def elements (l : Locals n) (span : Surface.Span) (hint : Option (Ty n)) :
    (es : List Surface.Expr) → Result (Σ a, {ts // List.Forall₂ (fun e t => C l e a t) es ts})
  | [] => do
    let some a := hint | reject span "empty literal needs an element type"
    return ⟨a, [], .nil⟩
  | e :: es => do
    let ⟨a, t, ht⟩ ← go l e hint
    let ⟨ts, hs⟩ ← items go l a es
    return ⟨a, t :: ts, .cons ht hs⟩

private def logicAt (span : Surface.Span) : (a : Ty n) → Result (LogicAt M a)
  | .bool => .ok .bool
  | .prod a b => do return .prod (← logicAt span a) (← logicAt span b)
  | _ => match R.full? with
    | some Q => .ok (.full Q)
    | none => reject span "full quantification is unavailable at this type"

private def equalityAt (span : Surface.Span) : (a : Ty n) → Result (EqualityAt M a)
  | .bool => .ok .bool
  | .prod a b => do return .prod (← equalityAt span a) (← equalityAt span b)
  | .list a => do return .list R.patterns.primitives (← equalityAt span a)
  | .nat => match R.sets with
    | .nominal k => .ok k.naturals
    | .predicate => (logicAt R span .nat).map LogicAt.equality
  | a => (logicAt R span a).map LogicAt.equality

private structure Display (l : Locals n) (e : Surface.Expr) where
  type : Ty n
  terms : List (Term F l.ctx type)
  checked : ∃ es, SetDisplay R type es e ∧ List.Forall₂ (fun x t => C l x type t) es terms

private def Display.wrap {l : Locals n} {e u : Surface.Expr} (v : Display (C := C) R l e)
    (lift : ∀ {es}, SetDisplay R v.type es e → SetDisplay R v.type es u) : Display (C := C) R l u :=
  ⟨v.type, v.terms, v.checked.imp fun _ h => ⟨lift h.1, h.2⟩⟩

private def display? (ascribed : Surface.Ty → Recur C) (item : Recur C)
    (l : Locals n) (hint : Option (Ty n)) (src : Surface.Expr) :
    Option (Result (Display (C := C) R l src)) :=
  match src with
  | ⟨s, .set es⟩ => some do
    let ⟨a, ts, hs⟩ ← elements item l s hint es
    return ⟨a, ts, es, .literal, hs⟩
  | ⟨_, .paren e⟩ => (display? ascribed item l hint e).map fun r => r.map fun v => v.wrap R .paren
  | ⟨_, .block e⟩ => (display? ascribed item l hint e).map fun r => r.map fun v => v.wrap R .block
  | ⟨s, .typed e ty⟩ =>
    let expected := R.patterns.annotation? ty
    (display? ascribed (ascribed ty) l (expected.bind R.sets.element?) e).map fun r => do
      let v ← r
      if h : expected = some (R.sets.type v.type) then return v.wrap R (.typed h)
      else reject s "IN set annotation mismatch"
  | _ => none
termination_by sizeOf src

private def annotation (p : Surface.Pattern) : Option (Ty n) :=
  match p with
  | ⟨_, .typed _ t⟩ => R.patterns.annotation? t
  | ⟨_, .paren q⟩ => annotation q
  | _ => none
termination_by sizeOf p

/-- A nominal head may hide a tuple under a field or a
constructor. Check the typed observations, including under aliases
and other patterns, before introducing any of the new names. -/
private def needsProjection : {a : Ty n} → Pat M a → Bool
  | _, .wild | _, .bind _ => false
  | _, .both p q => needsProjection p || needsProjection q
  | a, .via (b := b) v p =>
    ((a matches .named ..) && (v.shape matches .field _ | .ctor _) && !TupleShape.clear b) ||
      needsProjection p

private def resolve (l : Locals n) (p : Surface.Pattern) (a : Ty n) :
    Result {v // R.patterns.resolve l p a = .ok v} :=
  match R.patterns.resolve l p a with
  | .ok v => .ok ⟨v, rfl⟩
  | .error d => .error d

/-- Inferred binder monotypes by name and source location. -/
abbrev Hints (n : Nat) := Surface.Name → Option (Ty n)

private def rangeHint (hint : Hints n) (src : Surface.Pattern) : Option (Ty n) :=
  match src with
  | ⟨_, .app ⟨x, []⟩ []⟩ => hint x
  | ⟨_, .paren p⟩ => rangeHint hint p
  | _ => annotation R src
termination_by sizeOf src

private structure RangeResult (R : Config M n) (C : Child F n) (l : Locals n) (src : Binder) where
  type : Ty n
  domain : Domain M l.ctx type
  pat : Pat M type
  checked : Range R C l src domain pat

private def range (ascribed : Surface.Ty → Recur C) (hint : Hints n) (input : Option (Ty n))
    (l : Locals n) : (src : Binder) → Result (RangeResult R C l src)
  | .name x => do
    let some a := hint x <|> input | reject x.span s!"missing inferred type for {x.val}"
    let Q ← logicAt R x.span a
    return ⟨a, .unbounded Q, .bind x.val, .name⟩
  | .list p e => do
    let ⟨.list a, xs, hx⟩ ← go l e ((rangeHint R hint p <|> input).map Ty.list)
      | reject e.span "MEM requires a list"
    let ⟨⟨v, _⟩, h⟩ ← resolve R l p a
    return ⟨a, .list xs, v, .list hx h⟩
  | .set p e => do
    let expected := rangeHint R hint p <|> input
    if let some checked := display? R ascribed go l expected e then
      let ⟨a, ts, hs⟩ ← checked
      let ⟨⟨v, _⟩, hp⟩ ← resolve R l p a
      return ⟨a, .finite ts, v, by obtain ⟨_, hd, ht⟩ := hs; exact .finite hd ht hp⟩
    let ⟨b, t⟩ ← go l e (expected.map R.sets.type)
    let some a := R.sets.element? b | reject e.span "IN requires a set"
    if h : b = R.sets.type a then
      let ⟨s, hs⟩ := h ▸ t
      let ⟨⟨v, _⟩, hp⟩ ← resolve R l p a
      let Q ← logicAt R p.span a
      return ⟨a, .set Q (R.sets.unpack s), v, .set hs hp⟩
    else reject e.span "inconsistent set type"

private def location : Binder → Surface.Span
  | .name x => x.span
  | .list p _ | .set p _ => p.span

private def wrap {l : Locals n} {seen : List String} {src : Binder} {bs : List Binder}
    {a : Ty n} {dom : Domain M l.ctx a} {p : Pat M a}
    (h : Range R C l src dom p) (fresh : (introduced p seen).Nodup) :
    {b : Ty n} → (q : Query b) → {e // QueryOf R C (p.scope l) (introduced p seen) bs q e} →
      Result {e // QueryOf R C l seen (src :: bs) q e}
  | _, .quant u _, ⟨e, he⟩ => .ok ⟨.quant u dom p e, .quant h fresh he⟩
  | _, .set .., ⟨e, he⟩ => .ok ⟨.image dom p e, .image h fresh he⟩
  | _, .list .., ⟨e, he⟩ =>
    match dom, h with
    | .list xs, h => .ok ⟨.collect xs p e, .collect h fresh he⟩
    | _, _ => reject (location src) "list comprehension requires MEM binders"

/-- Delay the result type until the final scope. Each domain is elaborated once. -/
private def query (children : Scoped C σ) (ctx : σ) (hint : Hints n) (listOnly : Bool) {α : Type}
    (out : α → Ty n) (q : (i : α) → Query (out i))
    (leaf : σ → (l : Locals n) → (seen : List String) → Result (Σ i, {e // QueryOf R C l seen [] (q i) e}))
    (l : Locals n) (seen : List String) (inputs : List (Option (Ty n))) :
    (bs : List Binder) → Result (Σ i, {e // QueryOf R C l seen bs (q i) e})
  | [] => leaf ctx l seen
  | src :: bs => do
    if listOnly && !(src matches .list ..) then
      reject (location src) "list comprehension requires MEM binders"
    let ⟨a, _, p, h⟩ ← range R (children.recur ctx) (children.display ctx) hint inputs.head?.join l src
    if fresh : (introduced p seen).Nodup then
      let required := if needsProjection p then some (location src) else none
      let ctx ← children.enter ctx (.domain src) a (p.scope l) required
      let ⟨i, next⟩ ← query children ctx hint listOnly out q leaf (p.scope l) (introduced p seen) inputs.tail bs
      return ⟨i, ← wrap R h fresh (q i) next⟩
    else reject (location src) "duplicate comprehension or quantifier binding"

/-- Unify through nominal heads and transparent aliases. A phantom argument
needs a hint. No residual variable is defaulted. -/
private def payload (m : MonadInfo F) (span : Surface.Span) (a : Ty n)
    (hint : Option (Ty n)) : Result {b // applyT m.t b = a} := do
  let b ← match hint with
    | some t => pure t
    | none => do
      let problem := [(Inference.Pattern.encode (fun _ => .var 0) m.t,
        Inference.Pattern.encode Inference.Pattern.rigid a)]
      let some μ := Inference.solve problem | reject span "expected a monadic type"
      unless (μ 0).vars.isEmpty do reject span "undetermined monad parameter"
      pure (Inference.Pattern.decode Ty.param (fun _ => .bool) (μ 0))
  if h : applyT m.t b = a then return ⟨b, h⟩
  else reject span "inconsistent monad parameter"

private def actions (children : Scoped C σ) (ctx : σ) (path : Surface.Path)
    (types : Hints n) (m : MonadInfo F) (expected : Option (Ty n)) (result : Surface.Expr)
    (l : Locals n) (inputs : List (Option (Ty n))) :
    (bs : List (Surface.Pattern × Surface.Expr)) → Result (Σ b, {e // DoOf R C m b result l bs e})
  | [] => do
    let ⟨u, v⟩ ← children.result ctx l result expected
    let ⟨b, eq⟩ ← payload m result.span u none
    let ⟨t, ht⟩ := eq.symm ▸ v
    return ⟨b, .core t, .done ht⟩
  | (src, rhs) :: bs => do
    let hint := rangeHint R types src <|> inputs.head?.join
    let ⟨u, t⟩ ← children.recur ctx l rhs (hint.map (applyT m.t))
    let ⟨a, eq⟩ ← payload m rhs.span u hint
    let ⟨action, ha⟩ := eq.symm ▸ t
    let ⟨⟨p, _⟩, hp⟩ ← resolve R l src a
    let required := if needsProjection p then some src.span else none
    let ctx ← children.enter ctx (.action path src rhs u) a (p.scope l) required
    if total : p.irrefutable = true then
      let ⟨b, rest, he⟩ ← actions children ctx path types m expected result (p.scope l) inputs.tail bs
      return ⟨b, .bind (m.op a b) action p total rest, .bind ha hp he⟩
    else match hc : R.arbitrary? with
      | none => reject src.span "do pattern requires coverage"
      | some c =>
        let ⟨b, rest, he⟩ ← actions children ctx path types m expected result (p.scope l) inputs.tail bs
        return ⟨b, .bindCase (m.op a b) action p c rest, .bindCase ha hp hc he⟩

private def boolean (l : Locals n) (span : Surface.Span) (src : Surface.ExprNode) :
    Result (Checked R C l src .bool) :=
  match h : boolCall? R.ns l src with
  | some (.neg x) => do
    let ⟨p, hp⟩ ← child go l x .bool
    return ⟨.neg p, .neg h hp⟩
  | some (.binary op x y) => do
    let ⟨p, hp⟩ ← child go l x .bool
    let ⟨q, hq⟩ ← child go l y .bool
    return ⟨.binary op p q, .binary h hp hq⟩
  | none => reject span "expected a resolved Bool operation"

/-- The element can itself determine the type of an unrestricted binder. -/
private def elementHint (elem : Surface.Expr) (a : Ty n) (x : Surface.Name) : Option (Ty n) :=
  match elem with
  | ⟨_, .ident ⟨y, []⟩⟩ => if x.val = y.val then some a else none
  | ⟨_, .typed t _⟩ | ⟨_, .paren t⟩ => elementHint t a x
  | _ => none
termination_by sizeOf elem

abbrev Synth (R : Config M n) (C : Child F n) (l : Locals n) (src : Surface.ExprNode) :=
  Σ a, Checked R C l src a

private def listHint : Option (Ty n) → Option (Ty n)
  | some (.list a) => some a
  | _ => none

/-- Optional monotypes of whole inputs, in binder order. Domains,
actions and patterns are still checked in the preceding scope. -/
def synthScoped (children : Scoped C σ) (ctx : σ) (hint : Hints n) (inputs : List (Option (Ty n))) (l : Locals n) (span : Surface.Span)
    (expected : Option (Ty n)) : (src : Surface.ExprNode) → Result (Synth R C l src)
  | .list es => do
    let ⟨a, ts, hs⟩ ← elements (children.result ctx) l span (listHint expected) es
    return ⟨.list a, .list ts, .list hs⟩
  | .set [] => do
    let some a := expected.bind R.sets.element? | reject span "empty literal needs an element type"
    return ⟨R.sets.type a, R.sets.pack (.empty a), .empty⟩
  | .set es => do
    let ⟨a, ts, hs⟩ ← elements (children.result ctx) l span (expected.bind R.sets.element?) es
    let Q ← equalityAt R span a
    return ⟨R.sets.type a, R.sets.pack (.set Q ts), .set hs⟩
  | .quant u (b :: bs) body => do
    let ⟨_, e, h⟩ ← query R children ctx hint false (fun _ : Unit => .bool) (fun _ => .quant u body)
      (fun scope l _ => do
        let ⟨t, ht⟩ ← child (children.recur scope) l body .bool
        return ⟨(), .core t, .test ht⟩) l [] inputs (b :: bs)
    return ⟨.bool, e, .quant (by simp) h⟩
  | .comprehension true elem (b :: bs) pred => do
    let ⟨a, e, h⟩ ← query R children ctx hint true Ty.list (fun a => .list a elem pred)
      (fun scope l _ => do
        let ⟨a, t, ht⟩ ← children.result scope l elem (listHint expected)
        let ⟨g, hg⟩ ← child (children.recur scope) l pred .bool
        return ⟨a, .guard g (.list [t]) (.list []), .list ht hg⟩) l [] inputs (b :: bs)
    return ⟨.list a, e, .collect (by simp) h⟩
  | .comprehension false elem bs pred => do
    let names := setBinders R.ns (l.map Prod.fst) elem bs
    let infer := fun x => hint x <|> (expected.bind R.sets.element?).bind (fun a => elementHint elem a x)
    let ⟨a, e, h⟩ ← query R children ctx infer false setTy (fun a => .set a elem pred)
      (fun scope l _ => do
        let ⟨a, t, ht⟩ ← children.result scope l elem (expected.bind R.sets.element?)
        let ⟨g, hg⟩ ← child (children.recur scope) l pred .bool
        let Q ← equalityAt R span a
        return ⟨a, .guard g (.set Q [t]) (.set Q []), .set ht hg⟩) l [] inputs names
    return ⟨R.sets.type a, R.sets.pack e, .image h⟩
  | .doBlock path bs result =>
    match hm : R.monad? path with
    | none => reject path.root.span "expected a module with unary t, return and bind"
    | some m => do
      let ⟨b, e, he⟩ ← actions R children ctx path hint m expected result l inputs bs
      return ⟨applyT m.t b, e, .action hm he⟩
  | .quant _ [] _ | .comprehension true _ [] _ => reject span "expected binders"
  | src => do return ⟨.bool, ← boolean R (children.recur ctx) l span src⟩

def synthWith (hint : Hints n) (inputs : List (Option (Ty n))) (l : Locals n) (span : Surface.Span)
    (expected : Option (Ty n)) (src : Surface.ExprNode) : Result (Synth R C l src) :=
  synthScoped R go.plain () hint inputs l span expected src

/-- The expected type guides synthesis. Use check to enforce it. -/
def synth (hint : Hints n) (l : Locals n) (span : Surface.Span) (expected : Option (Ty n))
    (src : Surface.ExprNode) : Result (Synth R C l src) :=
  synthWith R go hint [] l span expected src

def check (hint : Hints n) (l : Locals n) (src : Surface.Expr) (a : Ty n) :
    Result (Checked R C l src.val a) := do
  let ⟨b, e⟩ ← synth R go hint l src.span (some a) src.val
  if eq : b = a then return eq ▸ e
  else reject src.span s!"expected {repr a}, found {repr b}"

/-- Decline other expressions without trying to interpret their identifiers. -/
def handles (ns : Elaboration.Namespace) (l : Locals n) : Surface.ExprNode → Bool
  | .list _ | .set _ | .quant .. | .doBlock .. | .comprehension .. => true
  | src => (boolCall? ns l src).isSome

end Silmaril.Logic.Lem.Sugar.Source
