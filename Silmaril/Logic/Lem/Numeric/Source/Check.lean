module

public import Silmaril.Logic.Lem.Numeric.Source.Expression
public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Check

/-! # Checking symbolic vector expressions before choosing any lengths -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

open Elaboration (Check reject simple curry)

variable {s : Signature} {F : Core.Fragment} {gs : Resolution F s} {ls : Locals s} {e : Surface.ExprNode}

def requireType (sp : Surface.Span) (a : s.params.Ty) (v : SynthIn gs ls e) :
    Check (CheckedIn gs ls e a) :=
  if h : Solver.compatible s.scheme.ranges v.1 a then
    .ok ⟨.convert v.2.term (Solver.compatible_sound h), .convert v.2.lowers⟩
  else reject sp "type mismatch or unproved size equality"

/-- Arguments present in the application spine, followed by an optional
expected result. An absent observation is checked against the inferred domain. -/
structure Expected (α : Type) where
  args : List (Option α) := []
  result : Option α := none

def Expected.hint {α} (ex : Expected α) (arr : α → α → α) : Option α :=
  ex.args.foldr (fun a b => arr <$> a <*> b) ex.result

abbrev Resolve (gs : Resolution F s) :=
  (p : Surface.Path) → Expected s.params.Ty → Check {g // gs.valid p g}

def Globals.resolve (refs : Globals F s) : Resolve refs.resolution := fun p _ =>
  match h : refs p with
  | some ref => .ok ⟨ref, h⟩
  | none => reject p.root.span "no resolved instance"

def identifierIn (resolve : Resolve gs) (ls : Locals s) (p : Surface.Path)
    (ex : Expected s.params.Ty) :
    Check (SynthIn gs ls (.ident p)) :=
  match h : ls.findFinIdx? (fun x => x.1 == p.root.val) with
  | some i =>
    if plain : p.rest = [] then .ok ⟨_, var ls i, .var plain h⟩
    else reject p.root.span "unsupported projection on a local"
  | none => do
    let ⟨ref, valid⟩ ← resolve p ex
    return ⟨_, ref.expr, .global h valid⟩

def identifier (refs : Globals F s) (ls : Locals s) (p : Surface.Path) :=
  identifierIn refs.resolve ls p {}

def domainIn (ns : Elaboration.Namespace) (ps : Params) (fuel : Nat) (p : Surface.Pattern)
    (hint : Option ps.Ty) : Check {v : String × ps.Ty // DomainIn ns ps p v.1 v.2} :=
  match h : simple p with
  | none => reject p.span "expected a variable parameter"
  | some (x, ann) =>
    if free : ns.constructorAt [x.val] = none then
      match ann with
      | none =>
        match hint with
        | none => reject p.span "missing parameter type"
        | some a => .ok ⟨(x.val, a), free, x, none, h, rfl, by simp⟩
      | some t => do
        let ⟨a, ha⟩ ← lowerTypeIn ns ps fuel t
        return ⟨(x.val, a), free, x, some t, h, rfl, by simpa using ha⟩
    else reject p.span "constructor pattern in numeric function"

abbrev domain := domainIn initial

def access (x : Surface.Expr) (first : Surface.Length) (last : Option Surface.Length)
    (v : SynthIn gs ls x.val) (hint : Option s.params.Ty) :
    Check (SynthIn gs ls (.access x first last)) := do
  let some (a, w) := v.1.vector? | reject x.span "expected vector"
  let xs ← requireType x.span (.vector a w) v
  let ⟨lo, hl⟩ ← length s.params.sizes first
  match (dependent := true) last with
  | none =>
    if lt : Solver.proves s.scheme.ranges (.le (.add lo (.lit 1)) w) then
      return ⟨a, .index xs.term lo (Solver.sound lt), .index xs.lowers hl⟩
    else reject first.span "unproved strict index bound"
  | some last =>
    let ⟨hi, hh⟩ ← length s.params.sizes last
    if fits : Solver.proves s.scheme.ranges (.le hi w) then
      let expected := (hint.bind Ty.vector?).map Prod.snd
      match h : Solver.width? s.scheme.ranges lo hi expected with
      | none => reject first.span "unproved slice width"
      | some count =>
        return ⟨.vector a count, .slice xs.term lo hi count (Solver.width?_sound h)
          (Solver.sound fits), .slice xs.lowers hl hh⟩
    else reject last.span "unproved slice end bound"

def elements {a : s.params.Ty}
    (check : (e : Surface.Expr) → Check (CheckedIn gs ls e.val a)) :
    (xs : List Surface.Expr) → Check (∀ i : Fin xs.length, CheckedIn gs ls (xs.get i).val a)
  | [] => .ok fun i => i.elim0
  | x :: xs => do
    let t ← check x
    let ts ← elements check xs
    return Fin.cases t ts

/-- Proposals for unsigned domains and widths, and an independently
justified numeral reader supplied by the enclosing policy. -/
structure Hints (gs : Resolution F s) where
  domain : Surface.Pattern → Option s.params.Ty := fun _ => none
  slot : Surface.Pattern → Option (Width s) := fun _ => none
  numeral : (ls : Locals s) → Surface.Span → (raw : String) → (k : Nat) → (a : s.params.Ty) →
    Check {t // gs.numeral ls raw k a t} := fun _ sp _ _ _ => reject sp "unsupported Num.Numeral instance"

/-- Hints propagate from signatures and annotations. Synthesis alone never
asserts that the result has the hinted type. -/
def synthUsing (hints : Hints gs) (name : (ls : Locals s) → (p : Surface.Path) →
    Expected s.params.Ty → Check (SynthIn gs ls (.ident p))) :
    Nat → (ls : Locals s) → (e : Surface.Expr) → Expected s.params.Ty → Check (SynthIn gs ls e.val)
  | 0, _, e, _ => reject e.span "expression depth exhausted"
  | fuel+1, ls, ⟨sp, node⟩, ex =>
    let recur := synthUsing hints name fuel ls
    let hint := ex.hint Ty.arr
    let go := fun e result => recur e { result }
    let check := fun (a : s.params.Ty) (e : Surface.Expr) => do
      requireType e.span a (← go e (some a))
    match node with
    | .ident p => name ls p ex
    | .lit (.bool b) => .ok ⟨.bool, .leaf fun _ _ => .bool b, .bool⟩
    | .lit (.bit b) => .ok ⟨.bit, .bit b, .bit⟩
    | .lit (.num raw k) => do
      let some a := hint | reject sp "numeric literal needs a determined type"
      let ⟨t, h⟩ ← hints.numeral ls sp raw k a
      return ⟨a, t, .numeral h⟩
    | .lengthVar x => do
      let ⟨w, hw⟩ ← length s.params.sizes ⟨sp, .var x⟩
      return ⟨.nat, .size w, .size hw⟩
    | .paren x => do
      let ⟨a, t, h⟩ ← recur x ex
      return ⟨a, t, .paren h⟩
    | .block x => do
      let ⟨a, t, h⟩ ← recur x ex
      return ⟨a, t, .block h⟩
    | .typed x t => do
      let ⟨a, ha⟩ ← lowerTypeIn gs.ns s.params fuel t
      let v ← check a x
      return ⟨a, v.term, .typed ha v.lowers⟩
    | .app f x => do
      let arg := (go x none).toOption
      let ⟨.arr a b, u⟩ ← recur f { ex with args := arg.map Sigma.fst :: ex.args }
        | reject f.span "expected function"
      let v ← match arg with
        | some v => requireType x.span a v
        | none => check a x
      return ⟨b, .app u.term v.term, .app u.lowers v.lowers⟩
    | .lambda (p :: rest) e =>
      if h : Linear gs.ns (p :: rest) then do
        let (dom, cod) := match hint with | some (.arr a b) => (some a, some b) | _ => (none, none)
        if (simple p).isSome then
          let ⟨(x, a), ha⟩ ← domainIn gs.ns s.params fuel p dom
          let ⟨b, t, ht⟩ ← synthUsing hints name fuel ((x, a) :: ls) (curry rest e) { result := cod }
          return ⟨.arr a b, .lam t, .lam h ha ht⟩
        else
          let inferred := hints.domain p
          let a ← match dom <|> inferred, annotation p with
            | some a, _ => pure a
            | none, some t => (lowerTypeIn gs.ns s.params fuel t).map Subtype.val
            | _, _ => reject p.span "missing pattern domain"
          let widths := if inferred.isSome then hints.slot else fun _ => none
          let ⟨c, hc⟩ ← readCaptureWith gs.ns s widths fuel p a
          let ⟨b, t, ht⟩ ← synthUsing hints name fuel (c.scope ls) (curry rest e) { result := cod }
          return ⟨.arr a b, c.lambda ls t, .patternLam h hc ht⟩
      else reject p.span "duplicate parameter"
    | .cases (some x) [(p, e)] =>
      if h : Linear gs.ns [p] then do
        let ⟨a, u, hu⟩ ← go x none
        let ⟨c, hc⟩ ← readCapture gs.ns s fuel p a
        let ⟨b, v, hv⟩ ← synthUsing hints name fuel (c.scope ls) e ex
        return ⟨b, .app (c.lambda ls v) u, .matchOne h hc hu hv⟩
      else reject p.span "duplicate pattern binding"
    | .cases none [(p, e)] => do
      let ⟨a, t, h⟩ ← recur ⟨sp, .lambda [p] e⟩ ex
      return ⟨a, t, .functionOne h⟩
    | .letIn b body =>
      match h : Elaboration.bindingRhs b with
      | none =>
        match h' : b.head with
        | .value p =>
          if lin : Linear gs.ns [p] then do
            let ⟨a, u, hu⟩ ← go (Elaboration.annotate b.annotation b.body) none
            let ⟨c, hc⟩ ← readCapture gs.ns s fuel p a
            let ⟨t, v, hv⟩ ← synthUsing hints name fuel (c.scope ls) body ex
            return ⟨t, .app (c.lambda ls v) u, .patternLet h' lin hc hu hv⟩
          else reject p.span "duplicate pattern binding"
        | _ => reject sp "unsupported local binding pattern"
      | some (x, rhs) =>
        if free : gs.ns.constructorAt [x.val] = none then do
          let ⟨a, u, hu⟩ ← go rhs none
          let ⟨t, v, hv⟩ ← synthUsing hints name fuel ((x.val, a) :: ls) body ex
          return ⟨t, .app (.lam v) u, .letIn h free hu hv⟩
        else reject x.span "constructor pattern in numeric binding"
    | .ite x y z => do
      let c ← check .bool x
      let ⟨a, t⟩ ← recur y ex
      let f ← check a z
      return ⟨a, .app (.app (.app (.cond a) c.term) t.term) f.term, .ite c.lowers t.lowers f.lowers⟩
    | .tuple [x, y] => do
      let (l, r) := match hint with | some (.prod a b) => (some a, some b) | _ => (none, none)
      let ⟨a, u⟩ ← go x l
      let ⟨b, v⟩ ← go y r
      return ⟨.prod a b, .app (.app (.pair a b) u.term) v.term, .pair u.lowers v.lowers⟩
    | .binop x op y => do
      let ⟨a, t, h⟩ ← recur ⟨sp, Elaboration.operatorApp x op y⟩ ex
      return ⟨a, t, .binop h⟩
    | .vector [] => do
      let some (a, _) := hint.bind Ty.vector? | reject sp "empty vector needs an element type"
      return ⟨.vector a (.lit 0), .literal 0 Fin.elim0, .literal fun i => i.elim0⟩
    | .vector (x :: xs) => do
      let ⟨a, head⟩ ← go x ((hint.bind Ty.vector?).map Prod.fst)
      let tail ← elements (check a) xs
      let ts : ∀ i : Fin (xs.length + 1), CheckedIn gs ls ((x :: xs).get i).val a :=
        Fin.cases head tail
      return ⟨_, .literal (xs.length + 1) (fun i => (ts i).term), .literal fun i => (ts i).lowers⟩
    | .access x first last => do
      access x first last (← go x none) hint
    | _ => reject sp "unsupported expression in numeric signature"

def synthWith := synthUsing (gs := gs) {}

def synthIn (resolve : Resolve gs) := synthWith (identifierIn resolve)

def synth (refs : Globals F s) (fuel : Nat) (ls : Locals s) (e : Surface.Expr) (hint : Option s.params.Ty) :
    Check (Synth refs ls e.val) :=
  synthIn refs.resolve fuel ls e { result := hint }

/-- Use after file layout, target selection and `Elaboration.bindingRhs`. -/
def checkIn (resolve : Resolve gs) (fuel : Nat) (e : Surface.Expr) (hints : Hints gs := {}) :
    Check (CheckedIn gs [] e.val s.scheme.body) := do
  requireType e.span s.scheme.body (← synthUsing hints (identifierIn resolve) fuel [] e { result := some s.scheme.body })

def check (refs : Globals F s) (fuel : Nat) (e : Surface.Expr) :
    Check (Checked refs [] e.val s.scheme.body) :=
  checkIn refs.resolve fuel e

end Silmaril.Logic.Lem.Numeric.Source
