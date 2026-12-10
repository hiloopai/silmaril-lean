module

public import Silmaril.Logic.Lem.Recursion.Lowering.Defs

/-! # Recognizing explicit calls in a resolved Core term -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {b : Ty n}

def Signature.apply (S : Signature n k) (i : Fin k) (t : Term F Γ (S.dom i)) :
    Term (F.sum S.fragment) Γ (S.cod i) :=
  .app ((S.function i).map Hom.right) (t.map Hom.left)

/-- Exact recognition, independent of the search algorithm. Calls must be
saturated and in tail position or on the right of an explicit local let.
No recursive reference may occur inside an ordinary term or argument. -/
inductive Reifies (F : Fragment) (S : Signature n k) :
    {d : Nat} → {Γ : Ctx n d} → {b : Ty n} →
    Term (F.sum S.fragment) Γ b → Body F S Γ b → Prop where
  | ret {d : Nat} {Γ : Ctx n d} {b : Ty n} (t : Term F Γ b) : Reifies F S (t.map Hom.left) (.ret t)
  | tail {d : Nat} {Γ : Ctx n d} (i : Fin k) (t : Term F Γ (S.dom i)) :
      Reifies F S (S.apply i t) (.tail i t)
  | call {d : Nat} {Γ : Ctx n d} {b : Ty n} (i : Fin k) (t : Term F Γ (S.dom i))
      {next : Term (F.sum S.fragment) (Γ.push (S.cod i)) b}
      {r : Body F S (Γ.push (S.cod i)) b} :
      Reifies F S next r → Reifies F S ((S.apply i t).letIn next) (.call i t r)

namespace Reify

variable {G : Fragment}

/-- Project only terms wholly in the old fragment, including under binders. -/
def old {d : Nat} (u : Linked (F.sum G) n d) :
    Option {t : Linked F n d // t.map Hom.left = u} :=
  match u with
  | .var i => some ⟨.var i, rfl⟩
  | .bool v => some ⟨.bool v, rfl⟩
  | .global ⟨s, .inl x, σ⟩ => some ⟨.global ⟨s, x, σ⟩, rfl⟩
  | .global ⟨_, .inr _, _⟩ => none
  | .lam a v => do
    let ⟨t, ht⟩ ← old v
    return ⟨.lam a t, congrArg (Linked.lam a) ht⟩
  | .app u v => do
    let ⟨t, ht⟩ ← old u
    let ⟨s, hs⟩ ← old v
    return ⟨.app t s, congrArg₂ Linked.app ht hs⟩

def oldTerm (Γ : Ctx n d) (b : Ty n) (u : Linked (F.sum G) n d) :
    Option {t : Term F Γ b // (t.map Hom.left).erase = u} := do
  let ⟨v, h⟩ ← old u
  match e : v.check Γ b with
  | none => none
  | some t => some ⟨t, by rw [Term.erase_map, (Linked.check_eq_some_iff t).mp e, h]⟩

/-- Reject changed type arguments even when the result type would coincide. -/
def member (r : Ref (F.sum S.fragment) n) :
    Option {i : Fin k // r = ⟨S.scheme i, .inr (.fn i), Ty.param⟩} :=
  match r with
  | ⟨_, .inl _, _⟩ => none
  | ⟨_, .inr (.fn i), σ⟩ =>
    let θ : Fin n → Ty n := σ
    if h : ∀ j, θ j = Ty.param j then
      some ⟨i, congrArg (Ref.mk (F := F.sum S.fragment) (S.scheme i) (.inr (.fn i))) (funext h)⟩
    else none

private theorem eraseFunction (i : Fin k) :
    (S.function (Γ := Γ) i).erase = .global ⟨_, .fn i, Ty.param⟩ :=
  Ref.erase_term _ _

def call (Γ : Ctx n d) (u : Linked (F.sum S.fragment) n d) :
    Option (Σ i, {t : Term F Γ (S.dom i) // (S.apply i t).erase = u}) :=
  match u with
  | .app (.global r) arg => do
    let ⟨i, hi⟩ ← member r
    let ⟨t, ht⟩ ← oldTerm Γ (S.dom i) arg
    return ⟨i, t, by
      rw [Signature.apply, Term.erase, ht, Term.erase_map, eraseFunction, hi]
      rfl⟩
  | _ => none

structure Checked (S : Signature n k) (Γ : Ctx n d) (b : Ty n)
    (u : Linked (F.sum S.fragment) n d) where
  term : Term (F.sum S.fragment) Γ b
  erased : term.erase = u
  body : Body F S Γ b
  reifies : Reifies F S term body

def check {d : Nat} (Γ : Ctx n d) (b : Ty n) (u : Linked (F.sum S.fragment) n d) :
    Option (Checked S Γ b u) :=
  if let some ⟨t, h⟩ := oldTerm Γ b u then
    some ⟨t.map Hom.left, h, .ret t, .ret t⟩
  else if let some ⟨i, arg, h⟩ := call Γ u then
    if e : S.cod i = b then
      some (e ▸ (⟨_, h, .tail i arg, .tail i arg⟩ : Checked S Γ (S.cod i) u))
    else none
  else match u with
  | .app (.lam a next) rhs => do
    let ⟨i, arg, h⟩ ← call Γ rhs
    if e : S.cod i = a then
      let v ← check (Γ.push (S.cod i)) b next
      return ⟨(S.apply i arg).letIn v.term, by simp only [Term.letIn, Term.erase, h, v.erased, e],
        .call i arg v.body, .call i arg v.reifies⟩
    else none
  | _ => none

end Reify

/-- Recognize a recursive body without changing the resolved term. -/
def reify (t : Term (F.sum S.fragment) Γ b) : Option {r // Reifies F S t r} := do
  let c ← Reify.check Γ b t.erase
  return ⟨c.body, Eq.mp (congrArg (fun v => Reifies F S v c.body) (Term.erase_injective c.erased))
    c.reifies⟩

end Silmaril.Logic.Lem.Recursion
