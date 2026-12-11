module

public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation
public import Silmaril.Logic.Lem.Elaboration.Shape.Result
public import Silmaril.Logic.Lem.Elaboration.Shape.Family
public import Silmaril.Logic.Lem.Numeric.Adapter.Position
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check

/-! # Evidence of source grouping at a checked expression type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ctx Ty)
open Numeric.Adapter (vectorParts closedSize ClosedSize)
open Numeric.Vector (vec)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- A missing scheme key can be recovered only when the entire
unspecialized scheme has unique grouping. -/
def originalScheme (ns : Namespace) (k : Key) (s : Core.Scheme) : Option (Scheme s) :=
  ns.schemeKey k s <|> recover s.body

/-- This records grouping at an independently checked carrier.
Local binders shadow canonical keys. All occurrences of a scheme
parameter share one valid source key. -/
inductive Grouping (w : World) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (δ : Locals Γ) : Surface.ExprNode → Ty ps.length → Prop where
  | clear {e a} : TupleShape.clear a → Grouping w ns ps ls Γ δ e a
  | localKey {p i x} : ls.finIdxOf? p.root.val = some i → p.rest = [] → δ i = some x →
      Grouping w ns ps ls Γ δ (.ident p) x.val
  | globalKey {p k entry x} (σ : Fin entry.1.arity → Ty ps.length) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) k →
      w.lookup k = some entry → originalScheme ns k entry.1 = some x →
      (∀ i, TupleShape.Valid (σ i)) → Grouping w ns ps ls Γ δ (.ident p) (x.val.subst σ)
  | paren {e a} : Grouping w ns ps ls Γ δ e.val a → Grouping w ns ps ls Γ δ (.paren e) a
  | block {e a} : Grouping w ns ps ls Γ δ e.val a → Grouping w ns ps ls Γ δ (.block e) a
  | typed {e t a} : TypeOf ns ps t.val a → Grouping w ns ps ls Γ δ e.val a →
      Grouping w ns ps ls Γ δ (.typed e t) a
  | nil {a} : TupleShape.Valid a → Grouping w ns ps ls Γ δ (.list []) (.list a)
  | list {e a} {es : List Surface.Expr} : Grouping w ns ps ls Γ δ e.val a →
      (∀ i, Grouping w ns ps ls Γ δ (es.get i).val a) → Grouping w ns ps ls Γ δ (.list (e :: es)) (.list a)
  | tuple {es : List Surface.Expr} (ks : Fin es.length → Ty ps.length) :
      2 ≤ es.length → (∀ i, Grouping w ns ps ls Γ δ (es.get i).val (ks i)) →
      Grouping w ns ps ls Γ δ (.tuple es) (TupleShape.tuple (List.ofFn ks))
  | app {f x a b} : Grouping w ns ps ls Γ δ f.val (.arr a b) → Grouping w ns ps ls Γ δ x.val a →
      Grouping w ns ps ls Γ δ (.app f x) b
  | familyApp {f x d ds b} (u : FamilyFit w ns ls f.val (d :: ds) b) :
      Grouping w ns ps ls Γ δ x.val d →
      Grouping w ns ps ls Γ δ (.app f x) (ds.foldr Ty.arr u.fit.result.val)
  | emptyVector {a} : TupleShape.Valid a → Grouping w ns ps ls Γ δ (.vector []) (vec a 0)
  | vector {xs : List Surface.Expr} {a} : 0 < xs.length →
      (∀ i, Grouping w ns ps ls Γ δ (xs.get i).val a) →
      Grouping w ns ps ls Γ δ (.vector xs) (vec a xs.length)
  | index {x first a n lo} : Grouping w ns ps ls Γ δ x.val (vec a n) →
      ClosedSize first lo → lo < n → Grouping w ns ps ls Γ δ (.access x first none) a
  | slice {x first last a n lo hi} : Grouping w ns ps ls Γ δ x.val (vec a n) →
      ClosedSize first lo → ClosedSize last hi → lo ≤ hi → hi ≤ n →
      Grouping w ns ps ls Γ δ (.access x first (some last)) (vec a (hi-lo))
  | binop {l op r a} : Grouping w ns ps ls Γ δ (operatorApp l op r) a →
      Grouping w ns ps ls Γ δ (.binop l op r) a
  | ite {c t f a} : Grouping w ns ps ls Γ δ t.val a → Grouping w ns ps ls Γ δ f.val a →
      Grouping w ns ps ls Γ δ (.ite c t f) a

def Of (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) :
    Judgment Γ := fun δ e _ x => Grouping w ns ps ls Γ δ e x.val

/-- Split only as many products as the original source arity requires.
The last component may itself be a tuple. -/
def split {n} : Nat → Ty n → Option (List (Ty n))
  | 1, a => some [a]
  | k+2, .prod a b => (split (k+1) b).map (a :: ·)
  | _, _ => none

def reference (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (p : Surface.Path) (a : Ty ps.length) (hint : Option (TupleShape.Key a) := none) :
    Option {x : TupleShape.Key a // Of w ns ps ls Γ δ (.ident p) x} :=
  match hl : ls.finIdxOf? p.root.val with
  | some i =>
    if hp : p.rest = [] then
      match h : δ i with
      | some x => pack a x.val (Grouping.localKey hl hp h)
      | none => none
    else none
  | none => do
    let ⟨k, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
    match found : w.lookup k with
    | none => none
    | some c =>
      match hx : originalScheme ns k c.1 with
      | none => none
      | some x => do
        let ⟨σ, _⟩ ← (arguments c.1 a p.root.span).toOption
        if known : ∀ i, TupleShape.clear (σ i) then
          pack a (x.val.subst σ) (Grouping.globalKey σ hl hk found hx
            (fun i => (TupleShape.ofClear _ (known i)).property.1))
        else do
          let target ← hint
          let fit ← specialize x σ [] a (some target)
          let τ := fun i => (fit.args i).val
          pack a (x.val.subst τ) (Grouping.globalKey τ hl hk found hx (fun i => (fit.args i).property.1))

/-- Propose a function carrier from a local, a monomorphic global
or an annotation. The reader checks the original head at this type. -/
def headType (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) :
    Nat → Surface.ExprNode → Option (Ty ps.length)
  | 0, _ => none
  | _+1, .ident p => do
    if let some i := ls.finIdxOf? p.root.val then
      guard p.rest.isEmpty
      return Γ i
    let ⟨k, _⟩ ← (ns.resolve p.root.span (components p)).toOption
    let ⟨⟨0, a⟩, _⟩ ← w.lookup k | none
    return a.subst Fin.elim0
  | fuel+1, .typed _ t => (lowerTypeIn ns ps fuel t).toOption.map Subtype.val
  | fuel+1, .paren t | fuel+1, .block t => headType w ns ps ls Γ fuel t.val
  | fuel+1, .vector (x :: xs) => do
    let a ← headType w ns ps ls Γ fuel x.val <|> parameterHint w ns fuel ls Γ x
    return vec a (1 + xs.length)
  | fuel+1, .access x first last => do
    let (a, _) ← vectorParts (← headType w ns ps ls Γ fuel x.val)
    match last with
    | none => return a
    | some hi => return vec a ((← (closedSize hi).toOption).val - (← (closedSize first).toOption).val)
  | fuel+1, .app f _ => do
    let .arr _ b ← headType w ns ps ls Γ fuel f.val | none
    return b
  | _, _ => none

/-- Collect original operands from right to left. Specialization solves
the *entire* arrow, checking repeated slots against both grouped operands
and the Core instance. There is no result key hint for an application. -/
def spine (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (child : (t : Surface.ExprNode) → (a : Ty ps.length) →
      Option {x : TupleShape.Key a // Of w ns ps ls Γ δ t x}) (b : Ty ps.length) :
    Nat → (e : Surface.ExprNode) → (ds : List (Ty ps.length)) →
    Option {x : TupleShape.Key b // Grouping w ns ps ls Γ δ e (ds.foldr Ty.arr x.val)}
  | 0, _, _ => none
  | fuel+1, e, ds =>
    let go := spine w ns ps ls Γ δ child b fuel
    match e with
    | .paren t => (go t.val ds).map fun x => ⟨x.val, .paren x.property⟩
    | .block t => (go t.val ds).map fun x => ⟨x.val, .block x.property⟩
    | .app f arg => do
      let a ← headType w ns ps ls Γ fuel arg.val <|> parameterHint w ns fuel ls Γ arg
      let ⟨k, h⟩ ← child arg.val a
      if let some u := familyFit w ns ls f.val (k.val :: ds) b then
        return ⟨u.fit.result, .familyApp u h⟩
      let ⟨out, ho⟩ ← go f.val (k.val :: ds)
      return ⟨out, .app ho h⟩
    | .ident p =>
      if free : ls.finIdxOf? p.root.val = none then do
        let ⟨name, resolved⟩ ← (ns.resolve p.root.span (components p)).toOption
        match found : w.lookup name with
        | none => none
        | some v =>
          match hk : originalScheme ns name v.1 with
          | none => none
          | some f => do
            let ty := (ds.map TupleShape.lower).foldr Ty.arr b
            let ⟨σ, _⟩ ← (arguments v.1 ty p.root.span).toOption
            let fit ← specialize f σ ds b none
            have h := Grouping.globalKey (ps := ps) (Γ := Γ) (δ := δ)
              (fun i => (fit.args i).val) free resolved found hk (fun i => (fit.args i).property.1)
            return ⟨fit.result, fit.fits.1 ▸ h⟩
      else none
    | _ => none

/-- Only a width proposal. The recursive key and the bounds below
are checked against the original operand and the requested carrier. -/
def vectorWidth (w : World) (ns : Namespace) (ps ls : List String) (Γ : Core.Ctx ps.length ls.length) :
    Nat → Surface.ExprNode → Option Nat
  | 0, _ => none
  | _+1, .vector xs => some xs.length
  | k+1, .paren x | k+1, .block x => vectorWidth w ns ps ls Γ k x.val
  | _+1, .access _ l (some h) => do return (← (closedSize h).toOption).val - (← (closedSize l).toOption).val
  | k+1, e => do return (← vectorParts (← headType w ns ps ls Γ k e)).2

def keyAt {n} (a k : Ty n) : Option (TupleShape.Key a) :=
  if h : TupleShape.Valid k ∧ TupleShape.lower k = a then some ⟨k, h⟩ else none

def itemKey {n} {c : Ty n} (a : Ty n) (x : TupleShape.Key c) : Option (TupleShape.Key a) := do
  let .list item := x.val | none
  keyAt a item

def readExpected (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) : Nat → (e : Surface.ExprNode) → (a : Ty ps.length) → Option (TupleShape.Key a) →
    Option {x : TupleShape.Key a // Of w ns ps ls Γ δ e x}
  | 0, _, _, _ => none
  | fuel+1, e, a, hint =>
    if h : TupleShape.clear a then some ⟨TupleShape.ofClear a h, .clear h⟩ else
    let recur := readExpected w ns ps ls Γ δ fuel
    let go := fun t b => recur t b none
    match e with
    | .ident p => reference w ns ps ls Γ δ p a hint
    | .paren t => (recur t.val a hint).map fun x => ⟨x.val, .paren x.property⟩
    | .block t => (recur t.val a hint).map fun x => ⟨x.val, .block x.property⟩
    | .typed e t => do
      let ⟨k, hk⟩ ← annotation ns ps fuel t a
      let ⟨x, hx⟩ ← recur e.val a (some k)
      if eq : x = k then return ⟨k, .typed hk (eq ▸ hx)⟩ else none
    | .vector [] => do
      let (b, _) ← vectorParts (← hint).val
      if valid : TupleShape.Valid b then pack a _ (Grouping.emptyVector valid) else none
    | .vector (x :: xs) => do
      let (b, _) ← vectorParts a
      let ⟨v, hv⟩ ← go x.val b
      let ks ← (gather (α := fun i : Fin xs.length => PLift (Of w ns ps ls Γ δ (xs.get i).val v))
        fun i => do
          let some t := go (xs.get i).val b | reject default "unknown vector element grouping"
          if eq : t.val = v then return ⟨eq ▸ t.property⟩
          else reject default "conflicting vector element grouping").toOption
      pack a _ (Grouping.vector (xs := x :: xs) (by simp) (Fin.cases hv fun i => (ks i).down))
    | .access x first last => do
      let n ← vectorWidth w ns ps ls Γ fuel x.val
      let b ← if last.isSome then (vectorParts a).map Prod.fst else some a
      let y ← go x.val (vec b n)
      let (elem, _) ← vectorParts y.val.val
      let ⟨lo, hl⟩ ← (closedSize first).toOption
      if same : y.val.val = vec elem n then
        have seen : Grouping w ns ps ls Γ δ x.val y.val.val := y.property
        have hy := same ▸ seen
        match (dependent := true) last with
        | none => if ok : lo < n then pack a _ (Grouping.index hy hl ok) else none
        | some last => do
          let ⟨hi, hh⟩ ← (closedSize last).toOption
          if ok : lo ≤ hi ∧ hi ≤ n then pack a _ (Grouping.slice hy hl hh ok.1 ok.2) else none
      else none
    | .list [] => do
      let .list b := a | none
      let item ← hint.bind (itemKey b)
      pack a _ (Grouping.nil item.property.1)
    | .list (h :: ts) => do
      let .list b := a | none
      let candidate := hint.bind (itemKey b)
      let ⟨x, hx⟩ ← recur h.val b candidate <|> do
        let item ← ts.findSome? fun t => (go t.val b).map Subtype.val
        recur h.val b (some item)
      let rest ← (gather (α := fun i : Fin ts.length => PLift (Of w ns ps ls Γ δ (ts.get i).val x))
        fun i => do
          let some y := recur (ts.get i).val b (some x) | reject default "unknown list element grouping"
          if eq : y.val = x then return ⟨eq ▸ y.property⟩
          else reject default "conflicting list element grouping").toOption
      pack a _ (Grouping.list hx fun i => (rest i).down)
    | .tuple es =>
      if width : 2 ≤ es.length then do
        let ts ← split es.length a
        let xs ← (gather (α := fun i : Fin es.length => {y // Grouping w ns ps ls Γ δ (es.get i).val y})
          fun i => do
            let some b := ts[i.val]? | reject default "tuple arity mismatch"
            let some x := go (es.get i).val b | reject default "unknown tuple grouping"
            return ⟨x.val.val, x.property⟩).toOption
        let ks := fun i => (xs i).val
        pack a _ (Grouping.tuple ks width fun i => (xs i).property)
      else none
    | .app f arg => do
      let some ty := headType w ns ps ls Γ fuel f.val
        | spine w ns ps ls Γ δ go a (fuel+1) (.app f arg) []
      let x ← go f.val ty
      have h : Grouping w ns ps ls Γ δ f.val x.val.val := x.property
      match key : x.val.val with
      | .arr u v => do
        let t ← go arg.val (TupleShape.lower u)
        have ht : Grouping w ns ps ls Γ δ arg.val t.val.val := t.property
        if agree : t.val.val = u then pack a v (Grouping.app (key ▸ h) (agree ▸ ht)) else none
      | _ => none
    | .binop l op r => (go (operatorApp l op r) a).map fun x => ⟨x.val, .binop x.property⟩
    | .ite _ t f => do
      let ⟨x, h⟩ ← go t.val a
      let ⟨y, g⟩ ← go f.val a
      if eq : y = x then return ⟨x, .ite h (eq ▸ g)⟩ else none
    | _ => none

def readNode (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (fuel : Nat) (e : Surface.ExprNode) (a : Ty ps.length) :=
  readExpected w ns ps ls Γ δ fuel e a none

def read (fuel : Nat) : Reader w ns ps ls Γ (Of w ns ps ls Γ) :=
  fun δ e a _ => readNode w ns ps ls Γ δ fuel e a

/-- The immediate components of a source tuple key. -/
def parts {n} : Ty n → Option (List (Ty n))
  | .prod a b => some [a, b]
  | .named c _ ts => if TupleShape.tagged c then some (List.ofFn ts) else none
  | _ => none

/-- Grouping of the next argument of a checked function. -/
def operand {f a b} (fuel : Nat) (δ : Locals Γ) (fn : Checked w ns ps ls Γ f (.arr a b)) :
    Option (Ty ps.length) := do
  guard (!TupleShape.clear a)
  let k ← fn.shape (read fuel) δ
  let .arr u _ := k.val.val | none
  return u

/-- A legacy recursive hook may add locals. Preserve a key only for
an unchanged trailing environment and recheck each requested carrier.
New locals never inherit the key of a shadowed spelling. -/
def Locals.forward {n} {ls : List String} {Γ : Ctx n ls.length} (δ : Locals Γ)
    (names : List String) (ctx : Ctx n names.length) : Locals ctx := fun i => do
  let extra := names.length - ls.length
  guard (extra ≤ i.val && names.drop extra == ls)
  if ok : i.val - extra < ls.length then
    let j : Fin ls.length := ⟨i.val - extra, ok⟩
    let k ← δ j
    if h : Γ j = ctx i then return ⟨k.val, k.property.1, k.property.2.trans h⟩ else none
  else none

/-- A parameter can carry grouping from its own annotation or the
enclosing arrow. Conflicting written groupings are an error. -/
def domainKey (ns : Namespace) (ps : List String) (fuel : Nat) (p : Surface.Pattern)
    (a : Ty ps.length) (expected : Option (Ty ps.length)) : Check (Option (TupleShape.Key a)) := do
  let ann := (simple p).bind Prod.snd
  let written := ann.bind fun t => (annotation ns ps fuel t a).map Subtype.val
  let given := expected.bind (keyAt a)
  if !TupleShape.clear a && ann.isSome && written.isNone then
    reject p.span "unknown tuple grouping on parameter"
  if let some k := written then
    if given.any (fun x => decide (k.val ≠ x.val)) then reject p.span "conflicting tuple grouping on parameter"
  return written <|> given

end Silmaril.Logic.Lem.Elaboration.Shape
