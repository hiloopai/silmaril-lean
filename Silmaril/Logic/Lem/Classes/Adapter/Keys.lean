module

public import Silmaril.Logic.Lem.Classes.Adapter.Interfaces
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

/-- For a nested qualified call the source function has no dictionary
prefix. Use the common grouping judgment with exactly the public
symbols of the resolver. The child term is checked in the real world. -/
abbrev Inputs (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) :=
  Elaboration.Shape.Of (Link.view w (ctx.names w)) ns ps ls Γ

def inputReader (ctx : Context) (fuel : Nat) : Reader w ns ps ls Γ (Inputs w ctx ns ps ls Γ) :=
  fun δ e a _ => Elaboration.Shape.readNode (Link.view w (ctx.names w)) ns ps ls Γ δ fuel e a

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
    guard (!clearUse u σ || !TupleShape.clear (s.body.subst σ))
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

end Silmaril.Logic.Lem.Classes.Adapter
