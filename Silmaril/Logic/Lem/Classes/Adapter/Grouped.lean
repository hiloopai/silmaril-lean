module

public import Silmaril.Logic.Lem.Classes.Adapter.Expression
public import Silmaril.Logic.Lem.Classes.Grouping.Source

/-! # Applying an overload before erasing the arities of tuple operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Recur Premise Check reject)

variable {F : Fragment} {n d : Nat} {s : Scheme} {Γ : Ctx n d}

/-- Only an original operand in a domain corresponding to the
constrained parameter may witness the source grouping of that goal. -/
def Argument (env : Given F Γ) (rs : List (Entry F)) (args : List Surface.Expr)
    (u : Symbol F s) (σ : Fin s.arity → Ty n) (i : Fin u.needs.length)
    (t : Term F Γ (u.signature.domains σ i)) : Prop :=
  let p := u.needs.get i
  ∃ shape, Grouping.Observed (Grouping.positions p.param s.body args) (σ p.param) shape ∧
    ∃ e : Evidence F (u.signature.goals σ i), Grouping.Choice rs shape e ∧ Builds env e t

def argument (env : Given F Γ) (rs : List (Entry F)) (args : List Surface.Expr)
    (u : Symbol F s) (σ : Fin s.arity → Ty n) (i : Fin u.needs.length) (fuel : Nat) :
    Option {t // Argument env rs args u σ i t} := do
  let p := u.needs.get i
  let ⟨shape, seen⟩ ← Grouping.observe fuel (Grouping.positions p.param s.body args) (σ p.param)
  let ⟨e, chose⟩ ← Grouping.choose rs fuel (u.signature.goals σ i) shape
  match h : e.build env with
  | none => none
  | some t => return ⟨t, shape, seen, e, chose, Evidence.build_iff.mp h⟩

/-- Keep the written order and exact arguments across parentheses. -/
inductive Spine : Surface.ExprNode → Surface.Path → List Surface.Expr → Prop where
  | name (p) : Spine (.ident p) p []
  | paren {f p xs} : Spine f.val p xs → Spine (.paren f) p xs
  | block {f p xs} : Spine f.val p xs → Spine (.block f) p xs
  | app {f x p xs} : Spine f.val p xs → Spine (.app f x) p (xs ++ [x])

def spine : (e : Surface.ExprNode) →
    Option {v : Surface.Path × List Surface.Expr // Spine e v.1 v.2}
  | .ident p => some ⟨(p, []), .name p⟩
  | .paren ⟨_, f⟩ => (spine f).map fun s => ⟨s.val, .paren s.property⟩
  | .block ⟨_, f⟩ => (spine f).map fun s => ⟨s.val, .block s.property⟩
  | .app ⟨_, f⟩ x => (spine f).map fun s => ⟨(s.val.1, s.val.2 ++ [x]), .app s.property⟩
  | _ => none

variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- A separate typed premise of the enclosing policy for each source operand. -/
inductive Applied (ls : List String) (Γ : Ctx ps.length ls.length) :
    {a : Ty ps.length} → Term F Γ a → List Surface.Expr →
    {b : Ty ps.length} → Term F Γ b → List (Premise F ps) → Prop where
  | nil {a} (u : Term F Γ a) : Applied ls Γ u [] u []
  | cons {a b c} {f : Term F Γ (.arr a b)} {t : Term F Γ a} {u : Term F Γ c} {x xs cs} :
      Applied ls Γ (.app f t) xs u cs → Applied ls Γ f (x :: xs) u (⟨ls, Γ, x.val, a, t⟩ :: cs)

structure CheckedArgs (w : World) (ns : Namespace) {a} (u : Term w.frag Γ a) (xs : List Surface.Expr) where
  type : Ty ps.length
  term : Term w.frag Γ type
  children : List (Premise w.frag ps)
  applied : Applied ls Γ u xs term children
  lowers : ∀ c ∈ children, Elaboration.Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

def checkArgs (go : Recur w ns ps) : {a : Ty ps.length} → (u : Term w.frag Γ a) →
    (xs : List Surface.Expr) → Check (CheckedArgs w ns u xs)
  | _, u, [] => .ok ⟨_, u, [], .nil _, by simp⟩
  | .arr a _, f, x :: xs => do
    let t ← Elaboration.requireType x.span a (← go ls Γ x (some a))
    let b ← checkArgs go (.app f t.term) xs
    return ⟨b.type, b.term, t.premise :: b.children, .cons b.applied, List.forall_mem_cons.mpr ⟨t.lowers, b.lowers⟩⟩
  | _, _, x :: _ => reject x.span "too many overloaded arguments"

/-- Specialization is a proposal. The rule below independently requires
canonical lookup, per-operand premises and all selected factory trees. -/
def proposeArgs (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (fuel : Nat) (s : Scheme)
    (xs : List Surface.Expr) (hint : Option (Ty ps.length)) : Option (Fin s.arity → Ty ps.length) := do
  let mut next := s.arity + 1
  let mut ex := (hint.map (Inference.Pattern.encode Inference.Pattern.rigid)).getD (.var s.arity)
  let mut eqs := []
  for x in xs.reverse do
    let a := hints w ctx ns ps ls Γ fuel next x
    next := a.next
    ex := Inference.Pattern.arrow a.type ex
    eqs := a.equations ++ eqs
  let μ ← Inference.solve ((Inference.instantiate s 0, ex) :: eqs)
  guard ((List.range s.arity).all fun i => (μ i).vars.isEmpty)
  return fun i => Inference.Pattern.decode Ty.param (fun _ => .bool) (μ i.val)

inductive Application (w : World) (ctx : Context) (ns : Namespace) (ps ls : List String)
    (Γ : Ctx ps.length ls.length) (e : Surface.ExprNode) :
    {a : Ty ps.length} → Term w.frag Γ a → List (Premise w.frag ps) → Prop where
  | intro {p k xs s a cs rs} (u : Symbol w.frag s) (σ : Fin s.arity → Ty ps.length)
      (ts : ∀ i, Term w.frag Γ (u.signature.domains σ i)) {out : Term w.frag Γ a} :
      Spine e p xs → ls.finIdxOf? p.root.val = none → ns.Resolves (Elaboration.components p) k →
      Exposes w ctx k ⟨s, u⟩ → Installed w ctx.factories rs →
      (∀ i, Argument (dictionaries ls Γ).env rs xs u σ i (ts i)) →
      Applied ls Γ (u.lower w.data σ ts) xs out cs → Application w ctx ns ps ls Γ e out cs

def groupedApp (ctx : Context) (go : Recur w ns ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (fuel : Nat) {r : Elaboration.Rules} (hr : w.rules = some r) (f x : Surface.Expr)
    (accept : ∀ a t cs, Application w ctx ns ps ls Γ (.app f x) t cs → r.step w.frame ns ps ls Γ (.app f x) a t cs)
    (hint : Option (Ty ps.length)) : Option (Check (Elaboration.Synth w ns ps ls Γ (.app f x))) := do
  let ⟨(p, xs), origin⟩ ← spine (.app f x)
  if free : ls.finIdxOf? p.root.val = none then
    let ⟨k, name⟩ ← (ns.resolve p.root.span (Elaboration.components p)).toOption
    let ⟨⟨s, u⟩, found⟩ ← expose w ctx k
    guard (!(Symbol.needs u).isEmpty)
    let σ ← proposeArgs w ctx ns ps ls Γ fuel s xs hint
    guard (!clearUse u σ)
    return do
      let some ⟨rs, installed⟩ := load w ctx.factories | reject f.span "invalid class table"
      let some ds := collect fun i => argument (dictionaries ls Γ).env rs xs u σ i fuel
        | reject f.span "missing dictionary or undetermined or inconsistent source tuple grouping"
      let ts := fun i => (ds i).val
      let b ← checkArgs go (Symbol.lower w.data u σ ts) xs
      let rule := accept _ _ _ (.intro u σ ts origin free name found installed (fun i => (ds i).property) b.applied)
      return ⟨b.type, Elaboration.Checked.adaptStep b.term b.children hr rule b.lowers⟩
  else none

end Silmaril.Logic.Lem.Classes.Adapter
