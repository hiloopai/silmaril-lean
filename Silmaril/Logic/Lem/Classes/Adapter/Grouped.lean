module

public import Silmaril.Logic.Lem.Classes.Adapter.Expression
public import Silmaril.Logic.Lem.Classes.Grouping.Source

/-! # Applying an overload before erasing the arities of tuple operands -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Adapter
open Core
open Elaboration (World Namespace Premise)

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
    -- An unrecognized operand (e.g. vector access) contributes only a
    -- fresh variable. Recover its carrier without choosing a tuple key.
    -- keyedApp still checks the complete operand, bounds and source key.
    let dom := match a.type, a.equations with
      | .var _, [] =>
        ((Elaboration.Shape.headType w ns ps ls Γ fuel x.val).map
          (Inference.Pattern.encode Inference.Pattern.rigid)).getD a.type
      | _, _ => a.type
    ex := Inference.Pattern.arrow dom ex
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

end Silmaril.Logic.Lem.Classes.Adapter
