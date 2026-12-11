module

public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check
public import Silmaril.Logic.Lem.Elaboration.Shape.Expression

/-! # Bidirectional elaboration with explicit global instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

variable {w : World} {ns : Namespace} {ps ls : List String}
variable {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}

def requireType (span : Surface.Span) (a : Ty ps.length) (v : Synth w ns ps ls Γ e) :
    Check (Checked w ns ps ls Γ e a) :=
  if h : v.1 = a then .ok (h ▸ v.2)
  else reject span s!"type mismatch, expected {repr a}, found {repr v.1}"

/-- Keep the synthesized term at its own type. A nominal argument vector
can agree with the annotation only pointwise. Moving the type derivation
along that equality leaves the term available for kernel reduction. -/
def checkAscription {src : Surface.Expr} {ty : Surface.Ty} {a : Ty ps.length}
    (ha : TypeIn ns ps ty.val a) (v : Synth w ns ps ls Γ src.val) :
    Check (Synth w ns ps ls Γ (.typed src ty)) :=
  if h : v.1 = a then .ok ⟨v.1, v.2.term, .typed (.inl (h.symm ▸ ha)) v.2.lowers⟩
  else reject src.span s!"type mismatch, expected {repr a}, found {repr v.1}"

theorem checkAscription_eq {src : Surface.Expr} {ty : Surface.Ty} {a : Ty ps.length}
    (ha : TypeIn ns ps ty.val a) (v : Synth w ns ps ls Γ src.val) :
    checkAscription ha v = (requireType src.span a v).bind
      (fun u => .ok ⟨a, u.term, .typed (.inl ha) u.lowers⟩) := by
  rcases v with ⟨b, u⟩; by_cases h : b = a
  · subst b; simp [Except.bind, checkAscription, requireType]
  · simp [Except.bind, checkAscription, requireType, h, reject]

def instanceArgs (s : Scheme) (hint : Option (Ty ps.length)) (span : Surface.Span) :
    Check (Fin s.arity → Ty ps.length) := do
  if h : s.arity = 0 then
    let empty : Fin s.arity → Ty ps.length := fun i => Fin.elim0 (Fin.cast h i)
    -- A nullary nominal constructor must agree with inference beneath
    -- its type argument binder. Keep the ordinary empty substitution
    -- for structural types so existing closed references reduce directly.
    if let .named .. := s.body then return rigidArgs empty
    return empty
  let some a := hint | reject span "polymorphic reference requires a complete type instance"
  return (← arguments s a span).val

/-- A curried monomorphic constructor can return a nominal type under
several arrows. Match the pattern hint only for the resolved constructor.
Keep the original reduction of ordinary and polymorphic references. -/
def constructorArgs {m n : Nat} (ns : Namespace) (path key : Key) (args : Fin m → Ty n) : Fin m → Ty n :=
  if m == 0 && ns.constructorAt path == some key then rigidArgs args else args

theorem constructorArgs_eq {m n : Nat} (ns : Namespace) (path key : Key) (args : Fin m → Ty n) :
    constructorArgs ns path key args = args := by
  simp only [constructorArgs, rigidArgs_eq, ite_self]

def identifier (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (p : Surface.Path) (hint : Option (Ty ps.length)) : Check (Synth w ns ps ls Γ (.ident p)) :=
  match hl : ls.finIdxOf? p.root.val with
  | some i =>
    if h : p.rest = [] then .ok ⟨Γ i, .var i, .var h hl⟩
    else reject p.root.span "unsupported field projection on local variable"
  | none => do
    let ⟨k, hk⟩ ← ns.resolve p.root.span (components p)
    match h : w.lookup k with
    | none =>
      if (ns.unavailableAt k).isSome then reject p.root.span s!"unavailable on the selected target: {repr k}"
      else reject p.root.span s!"no preceding definition of {repr k}"
    | some ⟨s, c⟩ =>
      let args ← instanceArgs (ps := ps) s hint p.root.span
      let r : Ref w.frag ps.length := ⟨s, c, constructorArgs ns (components p) k args⟩
      return ⟨r.type, .global r, .global r hl hk h⟩

def domainIn (ns : Namespace) (fuel : Nat) (ps : List String) (p : Surface.Pattern) (hint : Option (Ty ps.length)) :
    Check {v : String × Ty ps.length // DomainIn ns ps p v.1 v.2} :=
  match h : simple p with
  | none => reject p.span "unsupported parameter pattern"
  | some (x, none) =>
    match hint with
    | none => reject p.span "expected an annotated parameter or an arrow signature"
    | some a => .ok ⟨(x.val, a), x, none, h, rfl, by simp⟩
  | some (x, some t) =>
    match lowerTypeIn ns ps fuel t with
    | .ok ⟨a, ha⟩ => .ok ⟨(x.val, a), x, some t, h, rfl, by simpa using Or.inl ha⟩
    | .error err => do
      let some a := hint | throw err
      let some u := PartialDomain.template? ns ps fuel t | throw err
      let some ha := u.key? fuel a
        | reject t.span "partial parameter disagrees with the required domain or tuple grouping"
      have fits : Annotation.Fits ns ps t a := .inr ⟨ha.val, ha.property⟩
      return ⟨(x.val, a), x, some t, h, rfl, by simpa using fits⟩

abbrev domain := domainIn (.mk [] [] [])

/-- Pair the right spine intrinsically. Only actual source components
are sent back through the composed checker and its expression hooks. -/
def synthTupleKeys (go : (t : Surface.Expr) → Option (Ty ps.length) → Option (Ty ps.length) → Check (Synth w ns ps ls Γ t.val))
    (keys : List (Ty ps.length)) (l r : Surface.Expr) (xs : List Surface.Expr) (hint : Option (Ty ps.length)) :
    Check (Synth w ns ps ls Γ (.tuple (l :: r :: xs))) :=
  let (left, right) := match hint with
    | some (.prod a b) => (some a, some b)
    | _ => (none, none)
  (go l left keys.head?).bind fun ⟨a, t, ht⟩ => match xs with
  | [] => do
    let ⟨b, u, hu⟩ ← go r right keys.tail.head?
    return ⟨.prod a b, .app (.app ((Data.pair a b).map w.data) t) u, .pair ht hu⟩
  | x :: rest => do
    let ⟨b, u, hu⟩ ← synthTupleKeys go keys.tail r x rest right
    return ⟨.prod a b, .app (.app ((Data.pair a b).map w.data) t) u, .tuple ht hu⟩

def synthTuple (go : (t : Surface.Expr) → Option (Ty ps.length) → Check (Synth w ns ps ls Γ t.val)) :=
  synthTupleKeys (fun x h _ => go x h) []

/-- Once the element type is known, send the original elements through
the checker. A synthetic suffix is never a new source occurrence. -/
def synthListTail (a : Ty ps.length)
    (go : (e : Surface.Expr) → Check (Checked w ns ps ls Γ e.val a)) :
    (xs : List Surface.Expr) → Check (Checked w ns ps ls Γ (.list xs) (.list a))
  | [] => .ok ⟨(Lists.nil a).map w.lists, .nil⟩
  | h :: ts => do
    let x ← go h
    let rest ← synthListTail a go ts
    return ⟨.app (.app ((Lists.cons a).map w.lists) x.term) rest.term, .list x.lowers rest.lowers⟩

abbrev KeyRecur := RecurKeys

/-- An erased arrow can hide distinct tuple arities. Try the grouped
function first. If specialization needs the operand's key, require
evidence from both original nodes before admitting the application. -/
def checkArgument (fuel : Nat) (go : RecurKeys w ns ps) (δ : Shape.Locals Γ) {a b} (f x : Surface.Expr)
    (fn : Checked w ns ps ls Γ f.val (.arr a b)) (previous : Option (Checked w ns ps ls Γ x.val a) := none) :
    Check (Checked w ns ps ls Γ x.val a) := do
  if let some expected := Shape.operand fuel δ fn then
    return ← requireType x.span a (← go ls Γ δ x (some a) (some expected))
  let arg ← match previous with
    | some t => pure t
    | none => (go ls Γ δ x (some a) none).bind (requireType x.span a)
  if !TupleShape.clear a && (Shape.atOperand fuel δ fn arg).isNone then
    reject x.span "unknown or conflicting tuple grouping in application"
  return arg

/-- A later argument can fix the grouped domains of earlier polymorphic
operands. Recheck the entire prefix and the current operand through
the composed checker at those keys. -/
def checkPolyApp (fuel : Nat) (go : RecurKeys w ns ps) (δ : Shape.Locals Γ) (f x : Surface.Expr)
    (a b : Ty ps.length) (group : Option (Ty ps.length))
    (previous : Option (Checked w ns ps ls Γ x.val a) := none) :
    Check (Synth w ns ps ls Γ (.app f x)) := do
  unless TupleShape.clear a do
    let item := (Shape.readNode w ns ps ls Γ δ fuel x.val a).map fun t => t.val.val
    if let some (u, v) := Shape.arrowProposal w ns ls fuel f.val item group then
      if (Shape.keyAt (.arr a b) (.arr u v)).isSome then
        let fn ← requireType f.span (.arr a b) (← go ls Γ δ f (some (.arr a b)) (some (.arr u v)))
        let arg ← requireType x.span a (← go ls Γ δ x (some a) (some u))
        return ⟨b, .app fn.term arg.term, .app fn.lowers arg.lowers⟩
  let fn ← requireType f.span (.arr a b) (← go ls Γ δ f (some (.arr a b)) none)
  let arg ← checkArgument fuel go δ f x fn previous
  return ⟨b, .app fn.term arg.term, .app fn.lowers arg.lowers⟩

def synthNodeKeys (w : World) (ns : Namespace) (ps : List String)
    (fuel : Nat) (recur : KeyRecur w ns ps) : KeyRecur w ns ps
  | ls, Γ, δ, ⟨span, node⟩, hint, group =>
    let go := fun e a => recur ls Γ δ e a none
    let check : (e : Surface.Expr) → (a : Ty ps.length) → Check (Checked w ns ps ls Γ e.val a) :=
      fun e a => do requireType e.span a (← go e (some a))
    match node with
    | .ident p => identifier w ns ps ls Γ p hint
    | .lit (.bool b) => .ok ⟨.bool, .bool b, .bool⟩
    | .lit (.num ..) => reject span "unsupported Num.Numeral instance"
    | .paren e => do
      let ⟨a, t, h⟩ ← recur ls Γ δ e hint group
      return ⟨a, t, .paren h⟩
    | .block e => do
      let ⟨a, t, h⟩ ← recur ls Γ δ e hint group
      return ⟨a, t, .block h⟩
    | .typed e ty => do
      checkTupleShape fuel ty e
      match lowerTypeIn ns ps fuel ty with
      | .ok ⟨a, ha⟩ =>
        let key := (Shape.annotation ns ps fuel ty a).map fun x => x.val.val
        if !TupleShape.clear a && key.isNone then reject ty.span "unknown tuple grouping in annotation"
        checkAscription ha (← recur ls Γ δ e (some a) key)
      | .error err =>
        let some template := PartialDomain.template? ns ps fuel ty | throw err
        let ⟨a, t, child⟩ ← recur ls Γ δ e hint group
        let some h := template.key? fuel a
          | reject ty.span "partial ascription disagrees with the child type or tuple grouping"
        if !TupleShape.clear a then
          let some found := Shape.readExpected w ns ps ls Γ δ fuel e.val a (some h.val)
            | reject ty.span "unknown tuple grouping in ascribed child"
          unless found.val == h.val do reject ty.span "conflicting tuple grouping in partial ascription"
        return ⟨a, t, .typed (.inr ⟨h.val, h.property⟩) child⟩
    | .app f x => do
      if let some u := resolveExpr w ns fuel ls f then
        if let some p := (if implicitTypes u.val then Inference.infer Γ u.val else none) then
          if !p.type.vars.isEmpty then
            if let some b := hint then
              if let some a := argumentType Γ u.val b then
                return ← checkPolyApp fuel recur δ f x a b group
            let ⟨a, t, ht⟩ ← go x none
            let some b := appliedType Γ u.val a hint
              | reject span "inconsistent or undetermined application type"
            return ← checkPolyApp fuel recur δ f x a b group (some ⟨t, ht⟩)
      let ⟨.arr _ b, fn, hf⟩ ← go f none | reject f.span "applied a non-function"
      let v ← checkArgument fuel recur δ f x ⟨fn, hf⟩
      return ⟨b, .app fn v.term, .app hf v.lowers⟩
    | .binop l op r => do
      let ⟨a, t, h⟩ ← go ⟨span, operatorApp l op r⟩ hint
      return ⟨a, t, .binop h⟩
    | .lambda (p :: rest) e =>
      if h : distinct (p :: rest) then do
        let hint := hint <|> parameterHint w ns (fuel+1) ls Γ ⟨span, .lambda (p :: rest) e⟩
        let (dom, cod) := match hint with
          | some (.arr a b) => (some a, some b)
          | _ => (none, none)
        let ⟨(x, a), ha⟩ ← domainIn ns fuel ps p dom
        if (ns.constructorAt [x]).isSome then reject p.span "unsupported constructor parameter"
        let (left, right) := match group with
          | some (.arr u v) => (some u, some v)
          | _ => (none, none)
        let key ← Shape.domainKey ns ps fuel p a left
        let ⟨b, t, hb⟩ ← recur (x :: ls) (Γ.push a) (δ.push a key) (curry rest e) cod right
        return ⟨.arr a b, .lam t, .lam h ha hb⟩
      else reject p.span "duplicate parameter name"
    | .letIn binding body =>
      match h : bindingRhs binding with
      | none => reject span "unsupported local binding pattern"
      | some (x, rhs) => do
        if (ns.constructorAt [x.val]).isSome then reject x.span "unsupported constructor binding"
        let ⟨a, u, hu⟩ ← match go rhs none with
          | .ok t => pure t
          | .error err =>
            match localHint w ns (fuel+1) ls Γ ⟨span, .letIn binding body⟩ hint with
            | none => throw err
            | some dom => go rhs (some dom)
        let key := (Shape.readNode w ns ps ls Γ δ fuel rhs.val a).map Subtype.val
        let ⟨b, v, hv⟩ ← recur (x.val :: ls) (Γ.push a) (δ.push a key) body hint group
        return ⟨b, u.letIn v, .letIn h hu hv⟩
    | .ite c t f => do
      let pred ← check c .bool
      let ⟨a, yes, hy⟩ ← recur ls Γ δ t hint group
      let expected := group <|> (if TupleShape.clear a then none else
        (Shape.readNode w ns ps ls Γ δ fuel t.val a).map fun k => k.val.val)
      let no ← requireType f.span a (← recur ls Γ δ f (some a) expected)
      let cond := (Data.cond (Γ := Γ) a).map w.data
      return ⟨a, .app (.app (.app cond pred.term) yes) no.term, .ite pred.lowers hy no.lowers⟩
    | .tuple (l :: r :: xs) => do
      let keys := group.bind Shape.parts
      if keys.any (fun ts => ts.length != 2 + xs.length) then reject span "conflicting source tuple grouping"
      synthTupleKeys (recur ls Γ δ) (keys.getD []) l r xs hint
    | .list [] =>
      match hint with
      | some (.list a) => .ok ⟨.list a, (Lists.nil a).map w.lists, .nil⟩
      | _ => reject span "empty list requires a list type"
    | .list (h :: ts) => do
      let elt := match hint with | some (.list a) => some a | _ => none
      let elemKey := match group with | some (.list a) => some a | _ => none
      let ⟨a, x, hx⟩ ← recur ls Γ δ h elt elemKey
      let tailKey := elemKey <|> (if TupleShape.clear a then none else
        (Shape.readNode w ns ps ls Γ δ fuel h.val a).map fun k => k.val.val)
      let xs ← synthListTail a (fun e => do
        requireType e.span a (← recur ls Γ δ e (some a) tailKey)) ts
      let cons := (Lists.cons (Γ := Γ) a).map w.lists
      return ⟨.list a, .app (.app cons x) xs.term, .list hx xs.lowers⟩
    | .cons h t => do
      let ⟨a, u, hu⟩ ← recur ls Γ δ ⟨span, operatorApp h ⟨h.span, "::"⟩ t⟩ hint group
      return ⟨a, u, .cons hu⟩
    | .lit _ => reject span "unsupported literal"
    | .tuple _ => reject span "expected at least two tuple components"
    | .lambda [] _ => reject span "empty parameter list"
    | .backend _ => reject span "unsupported backend expression"
    | .lengthVar _ | .vector _ | .access .. => reject span "unsupported length or vector expression"
    | .record .. | .field .. => reject span "unsupported record or field expression"
    | .cases .. => reject span "unsupported pattern match"
    | .set _ | .comprehension .. => reject span "unsupported set or comprehension"
    | .quant .. => reject span "unsupported quantifier"
    | .doBlock .. => reject span "unsupported monadic expression"

/-- Leaves and transparent grouping already have exact bidirectional
rules. Compound expressions may constrain otherwise hidden instances. -/
def needsConstraints : Surface.ExprNode → Bool
  | .app .. | .binop .. | .cons .. | .ite .. | .lambda .. | .list .. | .tuple .. | .letIn .. => true
  | _ => false

/-- A local bound to an already determined atom needs no joint solve.
Keep its original explicit instance, also during kernel reduction. -/
def determinedLocal {F : Fragment} {n} : Surface.ExprNode → Inference.Expr F n → Bool
  | .letIn .., .app _ (.global (s := s) _) => s.arity == 0
  | .letIn .., .app _ (.var _) | .letIn .., .app _ (.bool _) => true
  | _, _ => false

def synthNode (w : World) (ns : Namespace) (ps : List String)
    (fuel : Nat) (recur : Recur w ns ps) : Recur w ns ps := fun ls Γ e hint =>
  synthNodeKeys w ns ps fuel (fun xs ctx _ t h _ => recur xs ctx t h)
    ls Γ (.empty Γ) e hint none

/-- A user scheme with an ambiguous product cannot be checked by
looking at the erased constraints alone. -/
def groupedGlobal {F : Fragment} {n} : Inference.Expr F n → Bool
  | .var _ | .bool _ => false
  | .global (s := s) _ => !TupleShape.clear s.body
  | .lam b => groupedGlobal b
  | .app f x => groupedGlobal f || groupedGlobal x

mutual

/-- A collection needs a common element type. A written triple can
also conflict with an instantiated pair domain, even when neither
the original scheme nor the final result is ambiguous. Inspect the
resolvable syntax before taking the erased inference shortcut. -/
def needsCompoundKeys : Surface.ExprNode → Bool
  | .list (_ :: _ :: _) | .tuple (_ :: _ :: _ :: _) => true
  | .list xs | .tuple xs => needsCompoundKeys.any xs
  | .paren ⟨_, x⟩ | .block ⟨_, x⟩ | .lambda _ ⟨_, x⟩ => needsCompoundKeys x
  | .app ⟨_, x⟩ ⟨_, y⟩ | .binop ⟨_, x⟩ _ ⟨_, y⟩ | .cons ⟨_, x⟩ ⟨_, y⟩
  | .letIn ⟨_, _, ⟨_, x⟩⟩ ⟨_, y⟩ => needsCompoundKeys x || needsCompoundKeys y
  | .ite ⟨_, c⟩ ⟨_, t⟩ ⟨_, f⟩ => needsCompoundKeys c || needsCompoundKeys t || needsCompoundKeys f
  | _ => false

def needsCompoundKeys.any : List Surface.Expr → Bool
  | [] => false
  | ⟨_, x⟩ :: xs => needsCompoundKeys x || needsCompoundKeys.any xs

end

/-- Collection expressions that require their own key even without
a signature. This includes the full application of a rebound (::). -/
def checksListKey (e : Surface.ExprNode) : Bool :=
  e matches .list (_ :: _ :: _) | .cons ..

/-- With no expected group, a list of several ambiguous elements still
needs one common key. For cons require the scoped operator's
application key, even if an expression hook supplied the term. -/
def checkListKeys (fuel : Nat) (δ : Shape.Locals Γ) (e : Surface.Expr)
    (v : Synth w ns ps ls Γ e.val) : Check (Synth w ns ps ls Γ e.val) :=
  if checksListKey e.val && !TupleShape.clear v.1 &&
      (v.2.shape (Shape.read fuel) δ).isNone then
    reject e.span "unknown or conflicting list element grouping"
  else .ok v

/-- These ordinary rules pass the expected grouping into each result
position. For a delegated lambda, only a uniquely grouped final result
can dispense with independent result evidence. -/
def passesGrouping {n} (ordinary : Bool) (e : Surface.ExprNode) (key : Ty n) : Bool :=
  match e with
  | .lambda ps _ =>
    ordinary || (ps.foldl (fun a _ => match a with | .arr _ b => b | _ => a) key |> TupleShape.clear)
  | .paren .. | .block .. | .letIn .. | .ite .. | .tuple .. | .list .. => ordinary
  | _ => false

def synthGroup (w : World) (hook : GroupExpressionHook w) (ns : Namespace) (ps : List String) :
    Nat → KeyRecur w ns ps
  | 0, _, _, _, e, _, _ => reject e.span "expression depth exhausted"
  | fuel+1, ls, Γ, δ, e, hint, group =>
    let recur := synthGroup w hook ns ps fuel
    let answer := hook ns ps recur ls Γ δ e hint group
    let result := match answer with
      | some result => result
      | none =>
        -- A grouped signature supplies binder keys which the erased
        -- resolver alone cannot propagate to a body or its branches.
        let grouped := group.any fun x => !TupleShape.clear x
        let inferred := if needsConstraints e.val && !grouped then
          (resolveExpr w ns (fuel+1) ls e).bind fun u =>
            if implicitTypes u.val && !determinedLocal e.val u.val && !groupedGlobal u.val &&
                !(List.finRange ls.length).any (fun i => !TupleShape.clear (Γ i)) then
              checkResolved Γ u hint
            else none
          else none
        match inferred with
        | some v =>
          if needsCompoundKeys e.val then synthNodeKeys w ns ps fuel recur ls Γ δ e (some v.1) group
          else .ok v
        | none => synthNodeKeys w ns ps fuel recur ls Γ δ e hint group
    match group with
    | none =>
      if checksListKey e.val then result.bind (checkListKeys (fuel+1) δ e)
      else result
    | some expected => do
      let t ← result
      let some k := Shape.keyAt t.1 expected | reject e.span "type mismatch for requested tuple grouping"
      unless TupleShape.clear t.1 do
        match Shape.readExpected w ns ps ls Γ δ (fuel+1) e.val t.1 (some k) with
        | some actual =>
          if actual.val.val ≠ expected then reject e.span "conflicting source tuple grouping"
        | none =>
          unless passesGrouping answer.isNone e.val expected do reject e.span "unknown source tuple grouping"
      return t

def synthUsing (w : World) (hook : GroupExpressionHook w) (ns : Namespace) (ps : List String)
    (fuel : Nat) : Recur w ns ps := fun ls Γ e hint =>
  synthGroup w hook ns ps fuel ls Γ (.empty Γ) e hint none

def synthWith (w : World) (hook : ExpressionHook w) :=
  synthUsing w hook.withoutKeys.withoutGroup

def checkBodyGroup (fuel : Nat) (w : World) (hook : GroupExpressionHook w)
    (ns : Namespace) (sig : Signature) (e : Surface.Expr) (key : Option (Shape.Scheme sig.scheme) := none) :
    Check (Checked w ns sig.params [] Fin.elim0 e.val sig.result) := do
  requireType e.span sig.result
    (← synthGroup w hook ns sig.params fuel [] Fin.elim0 (.empty _) e (some sig.result) (key.map Subtype.val))

def synthKeys (w : World) (hook : KeyExpressionHook w) :=
  synthGroup w hook.withoutGroup

def checkBodyKeys (fuel : Nat) (w : World) (hook : KeyExpressionHook w)
    (ns : Namespace) (sig : Signature) (e : Surface.Expr) (key : Option (Shape.Scheme sig.scheme) := none) :=
  checkBodyGroup fuel w hook.withoutGroup ns sig e key

def synth (w : World) := synthWith w (({} : Hooks w.rules w.types).expression w rfl rfl)

def checkBodyWith (fuel : Nat) (w : World) (hook : ExpressionHook w)
    (ns : Namespace) (sig : Signature) (e : Surface.Expr) :
    Check (Checked w ns sig.params [] Fin.elim0 e.val sig.result) := do
  requireType e.span sig.result (← synthWith w hook ns sig.params fuel [] Fin.elim0 e (some sig.result))

def checkBody (fuel : Nat) (w : World) :=
  checkBodyWith fuel w (({} : Hooks w.rules w.types).expression w rfl rfl)

end Silmaril.Logic.Lem.Elaboration
