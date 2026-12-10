module

public import Silmaril.Logic.Lem.Elaboration.Adapter.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check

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

def instanceArgs (s : Scheme) (hint : Option (Ty ps.length)) (span : Surface.Span) :
    Check (Fin s.arity → Ty ps.length) := do
  if h : s.arity = 0 then return fun i => Fin.elim0 (Fin.cast h i)
  let some a := hint | reject span "polymorphic reference requires a complete type instance"
  return (← arguments s a span).val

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
      let r : Ref w.frag ps.length := ⟨s, c, args⟩
      return ⟨r.type, .global r, .global r hl hk h⟩

def domainIn (ns : Namespace) (fuel : Nat) (ps : List String) (p : Surface.Pattern) (hint : Option (Ty ps.length)) :
    Check {v : String × Ty ps.length // DomainIn ns ps p v.1 v.2} :=
  match h : simple p with
  | none => reject p.span "unsupported parameter pattern"
  | some (x, none) =>
    match hint with
    | none => reject p.span "expected an annotated parameter or an arrow signature"
    | some a => .ok ⟨(x.val, a), x, none, h, rfl, by simp⟩
  | some (x, some t) => do
    let ⟨a, ha⟩ ← lowerTypeIn ns ps fuel t
    return ⟨(x.val, a), x, some t, h, rfl, by simpa using ha⟩

abbrev domain := domainIn (.mk [] [] [])

/-- Pair the right spine intrinsically. Only actual source components
are sent back through the composed checker and its expression hooks. -/
def synthTuple (go : (t : Surface.Expr) → Option (Ty ps.length) → Check (Synth w ns ps ls Γ t.val))
    (l r : Surface.Expr) (xs : List Surface.Expr) (hint : Option (Ty ps.length)) :
    Check (Synth w ns ps ls Γ (.tuple (l :: r :: xs))) :=
  let (left, right) := match hint with
    | some (.prod a b) => (some a, some b)
    | _ => (none, none)
  (go l left).bind fun ⟨a, t, ht⟩ => match xs with
  | [] => do
    let ⟨b, u, hu⟩ ← go r right
    return ⟨.prod a b, .app (.app ((Data.pair a b).map w.data) t) u, .pair ht hu⟩
  | x :: rest => do
    let ⟨b, u, hu⟩ ← synthTuple go r x rest right
    return ⟨.prod a b, .app (.app ((Data.pair a b).map w.data) t) u, .tuple ht hu⟩

/-- A hint guides search. Only `requireType` commits to the hinted result. -/
def synthNode (w : World) (ns : Namespace) (ps : List String)
    (fuel : Nat) (recur : Recur w ns ps) : Recur w ns ps
  | ls, Γ, ⟨span, node⟩, hint =>
    let go := recur ls Γ
    let check := fun (e : Surface.Expr) (a : Ty ps.length) => do
      requireType e.span a (← go e (some a))
    match node with
    | .ident p => identifier w ns ps ls Γ p hint
    | .lit (.bool b) => .ok ⟨.bool, .bool b, .bool⟩
    | .lit (.num ..) => reject span "unsupported Num.Numeral instance"
    | .paren e => do
      let ⟨a, t, h⟩ ← go e hint
      return ⟨a, t, .paren h⟩
    | .block e => do
      let ⟨a, t, h⟩ ← go e hint
      return ⟨a, t, .block h⟩
    | .typed e ty => do
      checkTupleShape fuel ty e
      let ⟨a, ha⟩ ← lowerTypeIn ns ps fuel ty
      let v ← check e a
      return ⟨a, v.term, .typed ha v.lowers⟩
    | .app f x => do
      if let some u := resolveExpr w ns fuel ls f then
        if let some p := (if implicitTypes u.val then Inference.infer Γ u.val else none) then
          if !p.type.vars.isEmpty then
            if let some b := hint then
              if let some a := argumentType Γ u.val b then
                let fn ← check f (.arr a b)
                let arg ← check x a
                return ⟨b, .app fn.term arg.term, .app fn.lowers arg.lowers⟩
            let ⟨a, t, ht⟩ ← go x none
            let some b := appliedType Γ u.val a hint
              | reject span "inconsistent or undetermined application type"
            let fn ← check f (.arr a b)
            return ⟨b, .app fn.term t, .app fn.lowers ht⟩
      let ⟨.arr a b, fn, hf⟩ ← go f none | reject f.span "applied a non-function"
      let v ← check x a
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
        let ⟨b, t, hb⟩ ← recur (x :: ls) (Γ.push a) (curry rest e) cod
        return ⟨.arr a b, .lam t, .lam h ha hb⟩
      else reject p.span "duplicate parameter name"
    | .letIn binding body =>
      match h : bindingRhs binding with
      | none => reject span "unsupported local binding pattern"
      | some (x, rhs) => do
        if (ns.constructorAt [x.val]).isSome then reject x.span "unsupported constructor binding"
        let ⟨a, u, hu⟩ ← go rhs none
        let ⟨b, v, hv⟩ ← recur (x.val :: ls) (Γ.push a) body hint
        return ⟨b, u.letIn v, .letIn h hu hv⟩
    | .ite c t f => do
      let pred ← check c .bool
      let ⟨a, yes, hy⟩ ← go t hint
      let no ← check f a
      let cond := (Data.cond (Γ := Γ) a).map w.data
      return ⟨a, .app (.app (.app cond pred.term) yes) no.term, .ite pred.lowers hy no.lowers⟩
    | .tuple (l :: r :: xs) => synthTuple go l r xs hint
    | .list [] =>
      match hint with
      | some (.list a) => .ok ⟨.list a, (Lists.nil a).map w.lists, .nil⟩
      | _ => reject span "empty list requires a list type"
    | .list (h :: ts) => do
      let elt := match hint with | some (.list a) => some a | _ => none
      let ⟨a, x, hx⟩ ← go h elt
      let xs ← check ⟨span, .list ts⟩ (.list a)
      let cons := (Lists.cons (Γ := Γ) a).map w.lists
      return ⟨.list a, .app (.app cons x) xs.term, .list hx xs.lowers⟩
    | .cons h t => do
      let ⟨a, u, hu⟩ ← go ⟨span, operatorApp h ⟨h.span, "::"⟩ t⟩ hint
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

def synthWith (w : World) (hook : ExpressionHook w) (ns : Namespace) (ps : List String) :
    Nat → Recur w ns ps
  | 0, _, _, e, _ => reject e.span "expression depth exhausted"
  | fuel+1, ls, Γ, e, hint =>
    let go := synthWith w hook ns ps fuel
    match hook ns ps go ls Γ e hint with
    | some result => result
    | none =>
      let inferred := if needsConstraints e.val then
        (resolveExpr w ns (fuel+1) ls e).bind fun u =>
          if implicitTypes u.val && !determinedLocal e.val u.val then checkResolved Γ u hint
          else none
        else none
      match inferred with
      | some v => .ok v
      | none => synthNode w ns ps fuel go ls Γ e hint

def synth (w : World) := synthWith w (({} : Hooks w.rules w.types).expression w rfl rfl)

def checkBodyWith (fuel : Nat) (w : World) (hook : ExpressionHook w)
    (ns : Namespace) (sig : Signature) (e : Surface.Expr) :
    Check (Checked w ns sig.params [] Fin.elim0 e.val sig.result) := do
  requireType e.span sig.result (← synthWith w hook ns sig.params fuel [] Fin.elim0 e (some sig.result))

def checkBody (fuel : Nat) (w : World) :=
  checkBodyWith fuel w (({} : Hooks w.rules w.types).expression w rfl rfl)

end Silmaril.Logic.Lem.Elaboration
