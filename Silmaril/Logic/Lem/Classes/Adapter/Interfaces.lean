module

public import Silmaril.Logic.Lem.Classes.Adapter.Grouped
public import Silmaril.Logic.Lem.Classes.Adapter.Structured.Keys
public import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Thms
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms

/-! # Declared and inferred source types of qualified symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (Namespace)
variable {n : Nat} {s : Scheme}

/-- An ambiguous inferred domain needs a key from the original
formal. The familiar flat case has unambiguous components. -/
inductive Formals : List Surface.Pattern → Ty n → Ty n → Prop where
  | clear {ps a} : TupleShape.clear a → Formals ps a a
  | pass {p ps a b t} : ¬TupleShape.clear (.arr a b) → TupleShape.clear a → Formals ps b t →
      Formals (p :: ps) (.arr a b) (.arr a t)
  | tuple {p ps xs a b t} : ¬TupleShape.clear (.arr a b) → ¬TupleShape.clear a → formalGroup p = some xs → 2 ≤ xs.length →
      (Grouping.components a).length = xs.length → (Grouping.components a).all TupleShape.clear →
      Formals ps b t → Formals (p :: ps) (.arr a b) (.arr (Grouping.tuple (Grouping.components a)) t)
  | structured {p ps a b t} (k : TupleShape.Key a) : Structured.Written p k.val →
      Formals ps b t → Formals (p :: ps) (.arr a b) (.arr k.val t)

def formalKeys (ps : List Surface.Pattern) (a : Ty n) : Option {t // Formals ps a t} :=
  if h : TupleShape.clear a then some ⟨a, .clear h⟩
  else match ps, a with
    | p :: rest, .arr a b => do
      let ⟨t, ht⟩ ← formalKeys rest b
      if hd : TupleShape.clear a then return ⟨.arr a t, .pass h hd ht⟩
      else match hp : formalGroup p with
        | none => do
          let ⟨k, hk⟩ ← Structured.domain (p.span.stop.offset + 1) p a
          if ok : TupleShape.Valid k ∧ TupleShape.lower k = a then
            return ⟨.arr k t, .structured ⟨k, ok⟩ hk ht⟩
          else none
        | some xs =>
          let ds := Grouping.components a
          if ok : 2 ≤ xs.length ∧ ds.length = xs.length ∧ ds.all TupleShape.clear then
            some ⟨.arr (Grouping.tuple ds) t, .tuple h hd hp ok.1 ok.2.1 ok.2.2 ht⟩
          else none
    | _, _ => none
termination_by structural ps

/-- Source declarations take precedence over inferred bindings. Check
the entire scheme in the selected slot, including the parameter count. -/
def interfaceSlot (ctx : Context) (ns : Namespace) (k : Elaboration.Key) :=
  ns.schemeBinding k <|> ctx.inferred.lookup k

def SchemeAt (ctx : Context) (ns : Namespace) (k : Elaboration.Key) (x : Elaboration.Shape.Scheme s) : Prop :=
  interfaceSlot ctx ns k = some ⟨s, x⟩ ∨ interfaceSlot ctx ns k = none ∧ TupleShape.clear s.body

def schemeAt (ctx : Context) (ns : Namespace) (k : Elaboration.Key) (s : Scheme) :
    Option {x : Elaboration.Shape.Scheme s // SchemeAt ctx ns k x} :=
  match h : interfaceSlot ctx ns k with
  | none =>
    if clear : TupleShape.clear s.body then some ⟨TupleShape.ofClear _ clear, .inr ⟨h, clear⟩⟩ else none
  | some b =>
    match hx : b.at? s with
    | none => none
    | some x => some ⟨x, .inl (h.trans (congrArg some ((b.at?_iff s x).mp hx)))⟩

/-- Record the domain of each name, without erasing tuple boundaries. -/
def namedDomains : List String → Ty n → Option (List (String × Ty n))
  | [], _ => some []
  | x :: xs, .arr a b => (namedDomains xs b).map ((x, a) :: ·)
  | _, _ => none

def formalName (p : Surface.Pattern) : Option String := do
  let (x, none) ← Elaboration.simple p | none
  return x.val

def actualName (e : Surface.Expr) : Option String :=
  match e.val with | .ident ⟨x, []⟩ => some x.val | _ => none

/-- Inferred aliases such as `tripleGreater x y = tripleLess y x`
preserve the entire grouped interface when the actual and formal
arguments permute names *with their respective domains*. -/
inductive Inferred (ctx : Context) (ns : Namespace) (ps : List Surface.Pattern)
    (e : Surface.ExprNode) : Elaboration.Shape.Scheme s → Prop where
  | formals {x} : Formals ps s.body x.val → Inferred ctx ns ps e x
  | forward {q : Qualified} {x p k args names uses formals actuals} (old : Elaboration.Shape.Scheme q.plain)
      (σ : Fin q.plain.arity → Ty s.arity) :
      Spine e p args → ps.mapM formalName = some names → args.mapM actualName = some uses →
      names.Nodup → p.root.val ∉ names → ns.Resolves (Elaboration.components p) k →
      ctx.qualified.lookup k = some q → SchemeAt ctx ns k old → (∀ i, TupleShape.clear (σ i)) →
      x.val = old.val.subst σ → namedDomains names x.val = some formals →
      namedDomains uses x.val = some actuals → formals.Perm actuals → Inferred ctx ns ps e x

def inferKey (ctx : Context) (ns : Namespace) (ps : List Surface.Pattern) (e : Surface.ExprNode) (s : Scheme) :
    Option {x : Elaboration.Shape.Scheme s // Inferred ctx ns ps e x} := do
  if let some ⟨t, ht⟩ := formalKeys ps s.body then
    if ok : TupleShape.Valid t ∧ TupleShape.lower t = s.body then return ⟨⟨t, ok⟩, .formals ht⟩
  let ⟨(p, args), head⟩ ← spine e
  match hp : ps.mapM formalName, ha : args.mapM actualName with
  | some names, some uses =>
    if free : names.Nodup ∧ p.root.val ∉ names then
      let ⟨k, hk⟩ ← (ns.resolve p.root.span (Elaboration.components p)).toOption
      match hq : ctx.qualified.lookup k with
      | none => none
      | some q =>
        let ⟨old, ho⟩ ← schemeAt ctx ns k q.plain
        let ⟨σ, _⟩ ← (Elaboration.arguments q.plain s.body p.root.span).toOption
        let t := old.val.subst σ
        if ok : (∀ i, TupleShape.clear (σ i)) ∧ TupleShape.Valid t ∧ TupleShape.lower t = s.body then
          match hs : namedDomains names t, hu : namedDomains uses t with
          | some ds, some us =>
            if perm : ds.Perm us then
              return ⟨⟨t, ok.2⟩, .forward old σ head hp ha free.1 free.2 hk hq ho ok.1 rfl hs hu perm⟩
            else none
          | _, _ => none
        else none
    else none
  | _, _ => none

/-- Consume only the supplied operands. The result can still be a function. -/
def splitDomains : Nat → Ty n → Option (List (Ty n) × Ty n)
  | 0, a => some ([], a)
  | k+1, .arr a b => do
    let (ds, r) ← splitDomains k b
    return (a :: ds, r)
  | _, _ => none

/-- A forwarded function at an install site. The original declaration
must specialize to precisely the expected grouped result, with one
unambiguous domain per consumed argument. This includes bare aliases.
The enclosing policy checks the original term and inserts dictionaries. -/
def Forwarded (w : Elaboration.World) (ctx : Context) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) {a : Ty n} (key : TupleShape.Key a) : Prop :=
  ∃ p xs k s, ∃ (u : Symbol w.frag s) (body : Elaboration.Shape.Scheme s)
      (σ : Fin s.arity → Ty n) (ds : List (Ty n)),
    Spine e p xs ∧ p.root.val ∉ ls ∧ ns.Resolves (Elaboration.components p) k ∧
    Exposes w ctx k ⟨s, u⟩ ∧ SchemeAt ctx ns k body ∧ (∀ i, TupleShape.clear (σ i)) ∧
    ds.length = xs.length ∧ ds.all TupleShape.clear ∧ body.val.subst σ = ds.foldr Ty.arr key.val

def forwarded (w : Elaboration.World) (ctx : Context) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) {a : Ty n} (key : TupleShape.Key a) :
    Option (PLift (Forwarded w ctx ns ls e key)) := do
  let ⟨(p, xs), head⟩ ← spine e
  if free : p.root.val ∉ ls then
    let ⟨k, hk⟩ ← (ns.resolve p.root.span (Elaboration.components p)).toOption
    let ⟨⟨s, u⟩, hu⟩ ← expose w ctx k
    let ⟨body, hb⟩ ← schemeAt ctx ns k s
    let (domains, r) ← splitDomains xs.length body.val
    let ⟨σ, _⟩ ← (Elaboration.arguments ⟨s.arity, r⟩ key.val p.root.span).toOption
    let ds := domains.map (·.subst σ)
    if ok : (∀ i, TupleShape.clear (σ i)) ∧ ds.length = xs.length ∧
        ds.all TupleShape.clear ∧ body.val.subst σ = ds.foldr Ty.arr key.val then
      return ⟨p, xs, k, s, u, body, σ, ds, head, free, hk, hu, hb, ok⟩
    else none
  else none

end Silmaril.Logic.Lem.Classes.Adapter
