module

public import Silmaril.Logic.Lem.Numeric.Source.Expression
public import Silmaril.Logic.Lem.Numeric.Source.Pattern.Check
public import Silmaril.Logic.Lem.Numeric.Source.Quantifiers.Evidence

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

/-- Unmarked types are already their own keys. A marked expression
can leave an application only when the residual key is the carrier. -/
structure Grouped (gs : Resolution F s) (ls : Locals s) (e : Surface.ExprNode) where
  type : s.params.Ty
  key? : Option s.params.Ty
  checked : CheckedIn gs ls e type (key?.getD type)

def Grouped.plain (u : SynthIn gs ls e) : Grouped gs ls e :=
  ⟨u.1, none, u.2⟩

def Grouped.close (sp : Surface.Span) : Grouped gs ls e → Check (SynthIn gs ls e)
  | ⟨a, none, u⟩ => .ok ⟨a, u⟩
  | ⟨a, some k, u⟩ =>
    if h : k = a then .ok ⟨a, u.term, by simpa only [Option.getD_some, h] using u.lowers⟩
    else reject sp "cannot discard symbolic tuple grouping"

structure Named (gs : Resolution F s) (p : Surface.Path) where
  ref : Global F s.params.types.length s.scheme.ranges
  key? : Option s.params.Ty
  valid : gs.valid p ref (key?.getD ref.type)

abbrev Resolve (gs : Resolution F s) :=
  (p : Surface.Path) → Expected s.params.Ty → Check (Named gs p)

def Globals.resolve (refs : Globals F s) : Resolve refs.resolution := fun p _ =>
  match h : refs p with
  | some ref => .ok ⟨ref, none, h, rfl⟩
  | none => reject p.root.span "no resolved instance"

def identifierIn (resolve : Resolve gs) (ls : Locals s) (p : Surface.Path)
    (ex : Expected s.params.Ty) :
    Check (Grouped gs ls (.ident p)) :=
  match h : ls.findFinIdx? (fun x => x.1 == p.root.val) with
  | some i =>
    if plain : p.rest = [] then .ok ⟨_, none, var ls i, .var plain h⟩
    else reject p.root.span "unsupported projection on a local"
  | none => do
    let ⟨ref, k, valid⟩ ← resolve p ex
    return ⟨_, k, ref.expr, .global h valid⟩

def identifier (refs : Globals F s) (ls : Locals s) (p : Surface.Path) :=
  (identifierIn refs.resolve ls p {}).bind (Grouped.close p.root.span)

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
        let ⟨a, ha⟩ ← ascribed ns ps fuel t hint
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

  full? : Option {q // gs.full q} := none

/-- Imports can encode the two singleton vector arguments by list
lookup. Use constant functions here so a capture and its scope reduce
in the kernel. See `captureDomain_eq`. -/
def captureDomain {n k} (a : Ty n k) : Ty n k :=
  match a.vector? with
  | some (b, w) => .vector b w
  | none => a

/-- Hints propagate from signatures and annotations. Synthesis alone never
asserts that the result has the hinted type. -/
def synthNode (hints : Hints gs)
    (step : (ls : Locals s) → (e : Surface.Expr) → Expected s.params.Ty → Check (SynthIn gs ls e.val))
    (fuel : Nat) (ls : Locals s) (sp : Surface.Span) (node : Surface.ExprNode) (ex : Expected s.params.Ty) :
    Check (SynthIn gs ls node) :=
    let recur := step ls
    let hint := ex.hint Ty.arr
    let go := fun e result => recur e { result }
    let check := fun (a : s.params.Ty) (e : Surface.Expr) => do
      requireType e.span a (← go e (some a))
    match node with
    | .lit (.bool b) => .ok ⟨.bool, .leaf fun _ _ => .bool b, .bool⟩
    | .lit (.bit b) => .ok ⟨.bit, .bit b, .bit⟩
    | .lit (.num raw k) => do
      let some a := hint | reject sp "numeric literal needs a determined type"
      let ⟨t, h⟩ ← hints.numeral ls sp raw k a
      return ⟨a, t, .numeral h⟩
    | .quant all (.name x :: bs) body => do
      let some q := hints.full? | reject sp "missing full quantification in the numeric scope"
      if h : gs.ns.constructorAt [x.val] = none ∧ bs.all (Quantifiers.fresh x.val) then
        let table := (Quantifiers.evidence gs.ns s.params fuel body.val (some .bool)).2
        let some a := table.lookup x.val | reject sp "missing quantified numeric domain"
        unless TupleShape.Symbolic.allowed false a do reject sp "ambiguous quantified tuple domain"
        let tail := Quantifiers.rest all bs body
        let u ← requireType sp .bool (← step ((x.val, a) :: ls) tail {result := some .bool})
        return ⟨.bool, Quantifiers.bind q.val all a u.term, .quant q.val q.property h.1 h.2 u.lowers⟩
      else reject sp "duplicate, restricted or constructor binder in a numeric quantifier"
    | .lengthVar x => do
      let ⟨w, hw⟩ ← length s.params.sizes ⟨sp, .var x⟩
      return ⟨.nat, .size w, .size hw⟩
    | .typed x t =>
      match lowerTypeIn gs.ns s.params fuel t with
      | .ok ⟨a, ha⟩ => do
        let v ← check a x
        return ⟨a, v.term, .typed (.inl ha) v.lowers⟩
      | .error err => do
        let some u := Partial.template? gs.ns s.params fuel t | throw err
        let ⟨a, v⟩ ← recur x ex
        let inst ← u.check a
        return ⟨a, v.term, .typed (.inr ⟨inst⟩) v.lowers⟩
    | .lambda (p :: rest) e =>
      if h : Linear gs.ns (p :: rest) then do
        let (dom, cod) := match hint with | some (.arr a b) => (some a, some b) | _ => (none, none)
        if (simple p).isSome then
          let ⟨(x, a), ha⟩ ← domainIn gs.ns s.params fuel p dom
          let ⟨b, t, ht⟩ ← step ((x, a) :: ls) (curry rest e) { result := cod }
          return ⟨.arr a b, .lam t, .lam h ha ht⟩
        else
          let inferred := hints.domain p
          let a ← match dom <|> inferred, annotation p with
            | some a, _ => pure a
            | none, some t => (lowerTypeIn gs.ns s.params fuel t).map Subtype.val
            | _, _ => reject p.span "missing pattern domain"
          let a := captureDomain a
          let widths := if inferred.isSome then hints.slot else fun _ => none
          let ⟨c, hc⟩ ← readCaptureWith gs.ns s widths fuel p a
          let ⟨b, t, ht⟩ ← step (c.scope ls) (curry rest e) { result := cod }
          return ⟨.arr a b, c.lambda ls t, .patternLam h hc ht⟩
      else reject p.span "duplicate parameter"
    | .cases (some x) [(p, e)] =>
      if h : Linear gs.ns [p] then do
        let ⟨a, u, hu⟩ ← go x none
        let ⟨c, hc⟩ ← readCapture gs.ns s fuel p a
        let ⟨b, v, hv⟩ ← step (c.scope ls) e ex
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
            let ⟨t, v, hv⟩ ← step (c.scope ls) body ex
            return ⟨t, .app (c.lambda ls v) u, .patternLet h' lin hc hu hv⟩
          else reject p.span "duplicate pattern binding"
        | _ => reject sp "unsupported local binding pattern"
      | some (x, rhs) =>
        if free : gs.ns.constructorAt [x.val] = none then do
          let ⟨a, u, hu⟩ ← go rhs none
          let ⟨t, v, hv⟩ ← step ((x.val, a) :: ls) body ex
          return ⟨t, .app (.lam v) u, .letIn h free hu hv⟩
        else reject x.span "constructor pattern in numeric binding"
    | .ite x y z => do
      let c ← check .bool x
      let ⟨a, t⟩ ← recur y ex
      let f ← check a z
      return ⟨a, .app (.app (.app (.cond a) c.term) t.term) f.term, .ite c.lowers t.lowers f.lowers⟩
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

/-- The fields collect the written arity. The term uses the native
right-associated binary products, the key uses the shared tuple head. -/
structure Fields (gs : Resolution F s) (ls : Locals s) (xs : List Surface.Expr) where
  type : s.params.Ty
  keys : List s.params.Ty
  count : keys.length = xs.length
  checked : CheckedIn gs ls (.tuple xs) type (TupleShape.Symbolic.tuple keys)

def fields (go : (e : Surface.Expr) → Option s.params.Ty → Check (Grouped gs ls e.val))
    (x y : Surface.Expr) (xs : List Surface.Expr) (hint : Option s.params.Ty) :
    Check (Fields gs ls (x :: y :: xs)) := do
  let (l, r) := match hint with | some (.prod a b) => (some a, some b) | _ => (none, none)
  let ⟨a, k, u⟩ ← go x l
  match (dependent := true) xs with
  | [] =>
    let ⟨b, j, v⟩ ← go y r
    return ⟨.prod a b, [k.getD a, j.getD b], rfl, .app (.app (.pair a b) u.term) v.term, .pair u.lowers v.lowers⟩
  | z :: zs =>
    let ⟨b, js, count, v⟩ ← fields go y z zs r
    return ⟨.prod a b, k.getD a :: js, congrArg Nat.succ count, .app (.app (.pair a b) u.term) v.term,
      .tuple u.lowers v.lowers count⟩

/-- The required key and the carrier must both agree on the whole
admitted domain. A proof of carrier equality alone cannot erase tags. -/
def Grouped.at (v : Grouped gs ls e) (sp : Surface.Span) (a d : s.params.Ty) :
    Check (CheckedIn gs ls e a d) :=
  if same : Solver.compatible s.scheme.ranges v.type a then
    if keys : Solver.compatible s.scheme.ranges (v.key?.getD v.type) d then
      .ok ⟨.convert v.checked.term (Solver.compatible_sound same),
        .keyedConvert v.checked.lowers (Solver.compatible_sound keys)⟩
    else reject sp "conflicting symbolic tuple grouping"
  else reject sp "type mismatch or unproved size equality"

def Grouped.apply {f x : Surface.Expr} (u : Grouped gs ls f.val)
    (arg : s.params.Ty → Check (Grouped gs ls x.val)) : Check (Grouped gs ls (.app f x)) :=
  match u with
  | ⟨.arr a b, none, h⟩ => do
    let v ← requireType x.span a (← (← arg a).close x.span)
    return ⟨b, none, .app h.term v.term, .app h.lowers v.lowers⟩
  | ⟨.arr a b, some (.arr d r), h⟩ => do
    let v ← (← arg a).at x.span a d
    return ⟨b, some r, .app h.term v.term, .app h.lowers v.lowers⟩
  | _ => reject f.span "expected function"

abbrev Reader (gs : Resolution F s) :=
  (ls : Locals s) → (p : Surface.Path) → Expected s.params.Ty → Check (Grouped gs ls (.ident p))

def synthKeys (hints : Hints gs) (name : Reader gs) :
    Nat → (ls : Locals s) → (e : Surface.Expr) → Expected s.params.Ty → Check (Grouped gs ls e.val)
  | 0, _, e, _ => reject e.span "expression depth exhausted"
  | fuel+1, ls, ⟨sp, node⟩, ex =>
    let recur := synthKeys hints name fuel
    let go := fun e result => recur ls e { result }
    match node with
    | .ident p => name ls p ex
    | .paren x => do
      let ⟨a, k, t, h⟩ ← recur ls x ex
      return ⟨a, k, t, .paren h⟩
    | .block x => do
      let ⟨a, k, t, h⟩ ← recur ls x ex
      return ⟨a, k, t, .block h⟩
    | .app f x => do
      let arg := (go x none).toOption
      let u ← recur ls f { ex with args := arg.map Grouped.type :: ex.args }
      u.apply (f := f) (x := x) fun a => match arg with
        | some v => .ok v
        | none => go x (some a)
    | .tuple (x :: y :: xs) => do
      let u ← fields go x y xs (ex.hint Ty.arr)
      return ⟨u.type, some (TupleShape.Symbolic.tuple u.keys), u.checked⟩
    | e =>
      let step := fun ls x guide => (recur ls x guide).bind (Grouped.close x.span)
      (synthNode hints step fuel ls sp e ex).map Grouped.plain

def synthUsing (hints : Hints gs) (name : Reader gs) (fuel : Nat)
    (ls : Locals s) (e : Surface.Expr) (ex : Expected s.params.Ty) : Check (SynthIn gs ls e.val) :=
  (synthKeys hints name fuel ls e ex).bind (Grouped.close e.span)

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
