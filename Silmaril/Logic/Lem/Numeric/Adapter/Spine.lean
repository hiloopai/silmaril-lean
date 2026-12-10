module

public import Silmaril.Logic.Lem.Numeric.Adapter.Grouping

/-! # Checking a numeric reference against its original application -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter
open Elaboration
open Classes.Adapter (Spine Applied)
open Core (Term Ctx)
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- The predicate at the head can inspect all operands, including those
outside parentheses. Every checked operand becomes a separate premise. -/
abbrev HeadRule (w : World) (ps ls : List String) (Γ : Ctx ps.length ls.length) :=
  Surface.Path → List Surface.Expr → (a : Core.Ty ps.length) → Term w.frag Γ a → Prop

def Application (H : HeadRule w ps ls Γ) (e : Surface.ExprNode) (r : Synth w ns ps ls Γ e) : Prop :=
  ∃ p xs a, ∃ (head : Term w.frag Γ a) (cs : List (Premise w.frag ps)), Spine e p xs ∧
    H p xs a head ∧ Applied ls Γ head xs r.2.term cs ∧
    ∀ c ∈ cs, Lowers w ns ps c.locals c.ctx c.node c.type c.term.erase

private theorem concat {a b c xs ys cs ds} {f : Term w.frag Γ a} {u : Term w.frag Γ b} {v : Term w.frag Γ c}
    (l : Applied ls Γ f xs u cs) (r : Applied ls Γ u ys v ds) :
    Applied ls Γ f (xs ++ ys) v (cs ++ ds) := by
  induction l with
  | nil => exact r
  | cons _ ih => exact .cons (ih r)

/-- Infer from right to left. Reuse each synthesized operand, rechecking
with its expected domain only when synthesis needed a type hint. -/
def onSpine (go : Recur w ns ps) (H : HeadRule w ps ls Γ) : (e : Surface.ExprNode) →
    ((p : Surface.Path) → (xs : List Surface.Expr) → Spine e p xs →
      Source.Expected (Ty ps.length 0) → Check {u : Synth w ns ps ls Γ (.ident p) // H p xs u.1 u.2.term}) →
    Source.Expected (Ty ps.length 0) → Check {r : Synth w ns ps ls Γ e // Application H e r}
  | .ident p, name, ex => do
    let ⟨u, h⟩ ← name p [] (.name p) ex
    return ⟨u, p, [], _, _, [], .name p, h, .nil _, by simp⟩
  | .paren f, name, ex => do
    let ⟨⟨a, t, h⟩, cert⟩ ← onSpine go H f.val (fun p xs h => name p xs (.paren h)) ex
    return ⟨⟨a, t, .paren h⟩, by
      obtain ⟨p, xs, b, v, cs, origin, rest⟩ := cert
      exact ⟨p, xs, b, v, cs, .paren origin, rest⟩⟩
  | .block f, name, ex => do
    let ⟨⟨a, t, h⟩, cert⟩ ← onSpine go H f.val (fun p xs h => name p xs (.block h)) ex
    return ⟨⟨a, t, .block h⟩, by
      obtain ⟨p, xs, b, v, cs, origin, rest⟩ := cert
      exact ⟨p, xs, b, v, cs, .block origin, rest⟩⟩
  | .app f x, name, ex => do
    let arg := (go ls Γ x none).toOption
    let actual := arg.map fun v => Ty.ofCore .param v.1
    let ⟨⟨.arr a b, u⟩, cert⟩ ← onSpine go (fun p xs => H p (xs ++ [x])) f.val
        (fun p xs h => name p (xs ++ [x]) (.app h)) {ex with args := actual :: ex.args}
      | reject f.span "applied a non-function"
    let v ← match arg with
      | some v => requireType x.span a v
      | none => requireType x.span a (← go ls Γ x (some a))
    return ⟨⟨b, .app u.term v.term, .app u.lowers v.lowers⟩, by
      obtain ⟨p, xs, t, head, cs, origin, rule, applied, children⟩ := cert
      exact ⟨p, xs ++ [x], t, head, cs ++ [v.premise], .app origin, rule, concat applied (.cons (.nil _)),
        List.forall_mem_append.mpr ⟨children, by simpa [Checked.premise] using v.lowers⟩⟩⟩
  | _, _, _ => reject default "expected a numeric application spine"

end Silmaril.Logic.Lem.Numeric.Adapter
