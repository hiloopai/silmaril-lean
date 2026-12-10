module

public import Silmaril.Logic.Lem.Classes.Adapter.Grouped
public import Silmaril.Logic.Lem.Classes.Grouping.Thms
public import Silmaril.Logic.Lem.Elaboration.Shape.Instance.Thms
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms

/-! # Dictionary arguments at source-certified rank-one instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Check reject Recur Premise)
open Elaboration.Shape (Locals Reader Judgment)
variable {F : Fragment} {n d : Nat} {s : Scheme} {Γ : Ctx n d}

/-- Only original flat tuple formals may determine an otherwise
ambiguous inferred domain. Every component must be unambiguous. -/
inductive Formals : List Surface.Pattern → Ty n → Ty n → Prop where
  | clear {ps a} : TupleShape.clear a → Formals ps a a
  | pass {p ps a b t} : ¬TupleShape.clear (.arr a b) → TupleShape.clear a → Formals ps b t →
      Formals (p :: ps) (.arr a b) (.arr a t)
  | tuple {p ps xs a b t} : ¬TupleShape.clear (.arr a b) → ¬TupleShape.clear a → formalGroup p = some xs → 2 ≤ xs.length →
      (Grouping.components a).length = xs.length → (Grouping.components a).all TupleShape.clear →
      Formals ps b t → Formals (p :: ps) (.arr a b) (.arr (Grouping.tuple (Grouping.components a)) t)

def formalKeys (ps : List Surface.Pattern) (a : Ty n) : Option {t // Formals ps a t} :=
  if h : TupleShape.clear a then some ⟨a, .clear h⟩
  else match ps, a with
    | p :: rest, .arr a b => do
      let ⟨t, ht⟩ ← formalKeys rest b
      if hd : TupleShape.clear a then return ⟨.arr a t, .pass h hd ht⟩
      else match hp : formalGroup p with
        | none => none
        | some xs =>
          let ds := Grouping.components a
          if ok : 2 ≤ xs.length ∧ ds.length = xs.length ∧ ds.all TupleShape.clear then
            some ⟨.arr (Grouping.tuple ds) t, .tuple h hd hp ok.1 ok.2.1 ok.2.2 ht⟩
          else none
    | _, _ => none
termination_by structural ps

/-- Grouping belongs to the canonical plain interface. A different
scheme in that slot is an error even for a clear carrier. -/
def SchemeAt (ctx : Context) (ns : Namespace) (k : Elaboration.Key) (x : Elaboration.Shape.Scheme s) : Prop :=
  ns.schemeBinding k = some ⟨s, x⟩ ∨ ns.schemeBinding k = none ∧
    (TupleShape.clear s.body ∨ ∃ ps q, ctx.formals.lookup k = some ps ∧
      ctx.qualified.lookup k = some q ∧ q.plain = s ∧ Formals ps s.body x.val)

def schemeAt (ctx : Context) (ns : Namespace) (k : Elaboration.Key) (s : Scheme) :
    Option {x : Elaboration.Shape.Scheme s // SchemeAt ctx ns k x} :=
  match h : ns.schemeBinding k with
  | none =>
    if clear : TupleShape.clear s.body then some ⟨TupleShape.ofClear _ clear, .inr ⟨h, .inl clear⟩⟩
    else match hp : ctx.formals.lookup k, hq : ctx.qualified.lookup k with
      | some ps, some q => do
        let ⟨t, ht⟩ ← formalKeys ps s.body
        if ok : q.plain = s ∧ TupleShape.Valid t ∧ TupleShape.lower t = s.body then
          return ⟨⟨t, ok.2⟩, .inr ⟨h, .inr ⟨ps, q, hp, hq, ok.1, ht⟩⟩⟩
        else none
      | _, _ => none
  | some b =>
    match hx : b.at? s with
    | none => none
    | some x => some ⟨x, .inl (h.trans (congrArg some ((b.at?_iff s x).mp hx)))⟩

/-- The *whole* selected factory tree, interpreted at its original carrier. -/
def ChosenAt (env : Given F Γ) (rs : List (Entry F)) (g : Goal n) (x : TupleShape.Key g.arg)
    (t : Term F Γ g.dict) : Prop :=
  ∃ p : Evidence F g, Grouping.Choice rs x.val p ∧ Builds env p t

def buildKey (env : Given F Γ) (rs : List (Entry F)) (fuel : Nat) (g : Goal n) (x : TupleShape.Key g.arg) :
    Option {t // ChosenAt env rs g x t} := do
  let ⟨p, hp⟩ ← Grouping.choose rs fuel g x.val
  match h : p.build env with
  | none => none
  | some t => return ⟨t, p, hp, Evidence.build_iff.mp h⟩

/-- One source judgment per original operand, in arrow order. -/
inductive Domains (R : Judgment Γ) (δ : Locals Γ) :
    Ty n → List Surface.Expr → List (Ty n) → Ty n → Prop where
  | nil (t) : Domains R δ t [] [] t
  | cons {x xs ds a b c} (k : TupleShape.Key a) :
      R δ x.val k → Domains R δ b xs ds c → Domains R δ (.arr a b) (x :: xs) (k.val :: ds) c

variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
variable {R : Judgment Γ}

/-- Check each child once, before choosing the head's dictionaries. -/
structure Operands (w : World) (ns : Namespace) (R : Judgment Γ) (δ : Locals Γ)
    (a : Ty ps.length) (xs : List Surface.Expr) where
  type : Ty ps.length
  keys : List (Ty ps.length)
  children : List (Premise w.frag ps)
  seen : Domains R δ a xs keys type
  apply : (f : Term w.frag Γ a) → {v : Term w.frag Γ type // Applied ls Γ f xs v children}
  lowers : ∀ c ∈ children, Elaboration.Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

def operands (go : Recur w ns ps) (read : Reader w ns ps ls Γ R) (δ : Locals Γ) :
    (a : Ty ps.length) → (xs : List Surface.Expr) → Check (Operands w ns R δ a xs)
  | a, [] => .ok ⟨a, [], [], .nil a, fun f => ⟨f, .nil f⟩, by simp⟩
  | .arr a b, x :: xs => do
    let t ← Elaboration.requireType x.span a (← go ls Γ x (some a))
    let some ⟨k, hk⟩ := t.shape read δ | reject x.span "overload needs the operand's source tuple grouping"
    let rest ← operands go read δ b xs
    let app := fun f : Term w.frag Γ (.arr a b) => rest.apply (.app f t.term)
    return ⟨rest.type, k.val :: rest.keys, t.premise :: rest.children, .cons k hk rest.seen,
      fun f => ⟨(app f).val, .cons (app f).property⟩, List.forall_mem_cons.mpr ⟨t.lowers, rest.lowers⟩⟩
  | _, x :: _ => reject x.span "too many overloaded arguments"

inductive KeyedApplication (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (R : Judgment Γ) (δ : Locals Γ) (e : Surface.ExprNode) :
    {a : Ty ps.length} → TupleShape.Key a → Term w.frag Γ a → List (Premise w.frag ps) → Prop where
  | intro {p k xs s a cs rs ds} (u : Symbol w.frag s) (σ : Fin s.arity → Ty ps.length)
      (body : Elaboration.Shape.Scheme s) (inst : Elaboration.Shape.Specialization body σ ds a (Elaboration.Shape.recover a))
      (ts : ∀ i, Term w.frag Γ (u.signature.domains σ i)) {out : Term w.frag Γ a} :
      Spine e p xs → ls.finIdxOf? p.root.val = none → ns.Resolves (Elaboration.components p) k →
      Exposes w ctx k ⟨s, u⟩ → SchemeAt ctx ns k body → Installed w ctx.factories rs →
      Domains R δ (s.body.subst σ) xs ds a →
      (∀ i, ChosenAt (dictionaries ls Γ).env rs (u.signature.goals σ i) (inst.args (u.needs.get i).param) (ts i)) →
      Applied ls Γ (u.lower w.data σ ts) xs out cs → KeyedApplication w ctx ns ps ls Γ R δ e inst.result out cs

/-- A failed key constraint commits to a diagnostic. Never retry the
same ambiguous call against the erased instance table. -/
def keyedApp (ctx : Context) (go : Recur w ns ps) (read : Reader w ns ps ls Γ R) (δ : Locals Γ)
    (fuel : Nat) {r : Elaboration.Rules} (hr : w.rules = some r) (f x : Surface.Expr)
    (accept : ∀ a key t cs, KeyedApplication w ctx ns ps ls Γ R δ (.app f x) key t cs →
      r.step w.frame ns ps ls Γ (.app f x) a t cs)
    (hint : Option (Ty ps.length)) : Option (Check (Elaboration.Synth w ns ps ls Γ (.app f x))) := do
  let ⟨(p, xs), origin⟩ ← spine (.app f x)
  if free : ls.finIdxOf? p.root.val = none then
    let ⟨k, name⟩ ← (ns.resolve p.root.span (Elaboration.components p)).toOption
    let ⟨⟨s, u⟩, found⟩ ← expose w ctx k
    guard (!(Symbol.needs u).isEmpty)
    let σ ← proposeArgs w ctx ns ps ls Γ fuel s xs hint
    guard (!clearCall u σ)
    return do
      let some ⟨body, declared⟩ := schemeAt ctx ns k s | reject f.span "missing or incompatible scheme tuple grouping"
      let args ← operands go read δ (s.body.subst σ) xs
      let some inst := Elaboration.Shape.specialize body σ args.keys args.type (Elaboration.Shape.recover args.type)
        | reject f.span "undetermined or inconsistent source tuple grouping"
      let some ⟨rs, installed⟩ := load w ctx.factories | reject f.span "invalid class table"
      let some ds := collect fun i => buildKey (dictionaries ls Γ).env rs fuel (u.signature.goals σ i)
          (inst.args (u.needs.get i).param)
        | reject f.span "missing dictionary for source tuple grouping"
      let ts := fun i => (ds i).val
      let out := args.apply (Symbol.lower w.data u σ ts)
      let rule := accept _ _ _ _ (.intro u σ body inst ts origin free name found declared installed
        args.seen (fun i => (ds i).property) out.property)
      return ⟨args.type, Elaboration.Checked.adaptStep out.val args.children hr rule args.lowers⟩
  else none

/-- The literal reader is independent of the local environment. -/
def Literal (Γ : Ctx n d) : Judgment Γ := fun _ e {a} k => Grouping.Marks e a k.val

def literalReader (fuel : Nat) : Reader w ns ps ls Γ (Literal Γ) := fun _ {e a} _ => do
  let ⟨v, marked⟩ ← Grouping.read fuel e a
  return ⟨⟨v, marked.carrier⟩, marked⟩

def Input (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) : Judgment Γ :=
  fun δ e _ k => Elaboration.Shape.Of w ns ps ls Γ δ e k ∨ Literal Γ δ e k

def inputReader (fuel : Nat) : Reader w ns ps ls Γ (Input w ns ps ls Γ) :=
  fun δ {_ _} c =>
    ((c.shape (Elaboration.Shape.read fuel) δ).map fun k => ⟨k.val, .inl k.property⟩) <|>
      ((c.shape (literalReader fuel) δ).map fun k => ⟨k.val, .inr k.property⟩)

end Silmaril.Logic.Lem.Classes.Adapter
