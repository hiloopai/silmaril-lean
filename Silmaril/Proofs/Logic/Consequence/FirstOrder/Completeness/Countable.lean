module

public import Silmaril.Logic.Consequence.FirstOrder.Syntax.Thms
public import Mathlib.Logic.Equiv.List

/-! Finite first-order syntax over countable arity-indexed symbol families. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL

variable {S : Signature} {k l m : ℕ}

section Codes

variable [∀ n, Encodable (S.Op n)]

private def term : Term S k → ℕ
  | .var i => Nat.pair 0 i
  | .app (n := n) o xs =>
    Nat.pair (n + 1) (Nat.pair (Encodable.encode o) (Encodable.encode (List.ofFn fun i => term (xs i))))

private theorem term_inj : Function.Injective (term (S := S) (k := k)) := by
  intro t
  induction t with
  | var i =>
    intro u h
    cases u <;> simp [term, Nat.pair_eq_pair] at h
    exact congrArg _ (Fin.ext h)
  | @app n o xs ih =>
    intro u h
    cases u with
    | var => simp [term, Nat.pair_eq_pair] at h
    | @app m o' ys =>
      simp only [term, Nat.pair_eq_pair, Nat.add_right_cancel_iff, Encodable.encode_inj] at h
      obtain ⟨rfl, ho, he⟩ := h
      rw [Encodable.encode_injective ho]
      exact congrArg _ (funext fun i => ih i (congrFun (List.ofFn_injective he) i))

variable [∀ n, Encodable (S.Rel n)]

private def form : {k : ℕ} → Formula S k → ℕ
  | _, .eq a b => Nat.pair 0 (Nat.pair (term a) (term b))
  | _, .rel (n := n) r xs =>
    Nat.pair 1 (Nat.pair n (Nat.pair (Encodable.encode r) (Encodable.encode (List.ofFn (term ∘ xs)))))
  | _, .tt => Nat.pair 2 0
  | _, .not p => Nat.pair 3 (form p)
  | _, .and p q => Nat.pair 4 (Nat.pair (form p) (form q))
  | _, .all p => Nat.pair 5 (form p)

private theorem form_inj : Function.Injective (form (S := S) (k := k)) := by
  intro p
  induction p <;> intro q h <;> cases q <;>
    simp only [form, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and, true_and,
      term_inj.eq_iff, Encodable.encode_inj] at h
  case rel.rel =>
    obtain ⟨rfl, hr, he⟩ := h
    rw [Encodable.encode_injective hr]
    exact congrArg _ (funext fun i => term_inj (congrFun (List.ofFn_injective he) i))
  all_goals grind

end Codes

theorem countableForm [∀ n, Countable (S.Op n)] [∀ n, Countable (S.Rel n)] :
    Countable (Formula S k) := by
  let op n := Encodable.ofCountable (S.Op n)
  let rel n := Encodable.ofCountable (S.Rel n)
  exact form_inj.countable

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness
