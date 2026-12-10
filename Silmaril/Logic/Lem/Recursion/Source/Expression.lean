module

public import Silmaril.Logic.Lem.Elaboration.Expression.Check
public import Silmaril.Logic.Lem.Recursion.Source.Defs

/-! # Source-directed conditional demand in typed function bodies -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (Scope World Check reject)

variable {w : World} {s : Scope} {bs : List Binding} (h : Header w s bs)

structure Expression (ls : List String) (Γ : Ctx 0 ls.length) (e : Surface.ExprNode) (b : Ty 0) where
  rhs : Elaboration.Checked h.declarations s.visible [] ls Γ e b
  body : Body w.frag h.sig Γ b
  demand : Demand w.data h.sig rhs.term body

def reserved (e : Surface.ExprNode) : Bool :=
  w.rules.any fun r => r.reserved s.visible e

def synth := Elaboration.synthWith h.declarations
  (fun _ _ _ _ _ e _ => if reserved (w := w) (s := s) e.val then
    some (reject e.span "reserved expression in recursive body") else none) s.visible []

/-- Use the linker's inference and resolution for ordinary expressions.
Recognition is over its typed AST, including the inferred type arguments. -/
def ordinary (fuel : Nat) (ls : List String) (Γ : Ctx 0 ls.length) (e : Surface.Expr) (b : Ty 0) :
    Check (Expression h ls Γ e.val b) := do
  let t ← synth h fuel ls Γ e (some b)
  let rhs ← Elaboration.requireType (ps := []) e.span b t
  let some ⟨body, proof⟩ := reify (F := w.frag) (S := h.sig) rhs.term
    | reject e.span "expected an ordinary term, a tail call or an explicit let binding a call"
  return ⟨rhs, body, .ordinary proof⟩

/-- Follow source conditionals through explicit call-result bindings. The
guard itself must be over old symbols and locals, including previous answers.
Unrecognized local lets fall back to ordinary expression elaboration. -/
def expression : Nat → (ls : List String) → (Γ : Ctx 0 ls.length) →
    (e : Surface.Expr) → (b : Ty 0) → Check (Expression h ls Γ e.val b)
  | 0, _, _, e, _ => reject e.span "recursive body depth exhausted"
  | fuel+1, ls, Γ, ⟨span, node⟩, b =>
    if reserved (w := w) (s := s) node then reject span "reserved expression in recursive body" else
    match node with
    | .paren e => do
      let v ← expression fuel ls Γ e b
      return ⟨⟨v.rhs.term, .paren v.rhs.lowers⟩, v.body, v.demand⟩
    | .block e => do
      let v ← expression fuel ls Γ e b
      return ⟨⟨v.rhs.term, .block v.rhs.lowers⟩, v.body, v.demand⟩
    | .typed e ty => do
      let ⟨a, ha⟩ ← Elaboration.lowerTypeIn s.visible [] fuel ty
      if eq : a = b then
        let v ← expression fuel ls Γ e b
        return ⟨⟨v.rhs.term, .typed (eq ▸ ha) v.rhs.lowers⟩, v.body, v.demand⟩
      else reject ty.span "recursive result type mismatch"
    | .ite c t f => do
      let pred ← Elaboration.requireType (ps := []) c.span .bool
        (← synth h fuel ls Γ c (some .bool))
      let some ⟨test, ht⟩ := Reify.oldTerm (F := w.frag) (G := h.sig.fragment) Γ .bool pred.term.erase
        | reject c.span "bind recursive calls in a guard with an explicit let"
      let yes ← expression fuel ls Γ t b
      let no ← expression fuel ls Γ f b
      let term := conditional (S := h.sig) w.data test yes.rhs.term no.rhs.term
      return ⟨⟨term, .ite (ht.symm ▸ pred.lowers) yes.rhs.lowers no.rhs.lowers⟩,
        .branch test yes.body no.body, .branch test yes.demand no.demand⟩
    | .letIn binding rest =>
      let fallback := fun (_ : Unit) => ordinary h (fuel+1) ls Γ ⟨span, .letIn binding rest⟩ b
      match hb : Elaboration.bindingRhs binding with
      | none => fallback ()
      | some (x, e) =>
        if (s.visible.constructorAt [x.val]).isSome then reject x.span "unsupported constructor binding" else
        match synth h fuel ls Γ e none with
        | .error _ => fallback ()
        | .ok ⟨a, rhs⟩ =>
          match Reify.call (F := w.frag) (S := h.sig) Γ rhs.term.erase with
          | none => fallback ()
          | some ⟨i, arg, eq⟩ =>
            if same : a = h.sig.cod i then do
              let v ← expression fuel (x.val :: ls) (Γ.push (h.sig.cod i)) rest b
              let term := (h.sig.apply i arg).letIn v.rhs.term
              have call : Elaboration.Lowers h.declarations s.visible [] ls Γ e.val (h.sig.cod i)
                  (h.sig.apply i arg).erase := by rw [eq, ← same]; exact rhs.lowers
              return ⟨⟨term, .letIn hb call v.rhs.lowers⟩, .call i arg v.body, .call i arg v.demand⟩
            else reject e.span "recursive call result type mismatch"
    | node => ordinary h (fuel+1) ls Γ ⟨span, node⟩ b

end Silmaril.Logic.Lem.Recursion.Source
