module

public import Silmaril.Logic.Consequence.FirstOrder.Derivation.Thms

/-! The constant requirement is sharp for the checker on closed sentences. -/

@[expose] public section

namespace Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness

open Silmaril.Logic.Institution.Examples.UFOL
open Silmaril.Consequence.FirstOrder

variable {S : Signature} {k l m : ℕ}

variable [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)]

variable [IsEmpty (S.Op 0)]

omit [∀ n, DecidableEq (S.Op n)] [∀ n, DecidableEq (S.Rel n)] in
private theorem no_term (t : Term S 0) : False := by
  induction t with
  | var i => exact Fin.elim0 i
  | @app n o _ ih =>
    cases n with
    | zero => exact isEmptyElim o
    | succ => exact ih 0

/-- A syntactic invariant for scope zero. There is no rule that can
instantiate a universal at that scope without a closed term. -/
private def erase : {k : ℕ} → Formula S k → Prop
  | _, .not p => ¬ erase p
  | _, .and p q => erase p ∧ erase q
  | _, _ => True

private def preserves (j : ND.Seq S) : Prop :=
  j.k = 0 → (∀ p ∈ j.ctx, erase p) → erase j.goal

private theorem step (r : ND.Rule S k) (hs : r.side = true)
    (hp : ∀ p ∈ r.prems, preserves p) : preserves r.concl := by
  cases r <;> simp only [ND.Rule.prems, ND.Rule.concl, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, preserves] at hp ⊢ <;>
    intro hk hg <;> subst k
  case hyp g p =>
    have h : p ∈ g := of_decide_eq_true hs
    exact hg _ h
  case weaken g d p =>
    have h : g ⊆ d := of_decide_eq_true hs
    exact hp rfl fun a ha => hg a (h ha)
  case allElim _ _ t => exact (no_term t).elim
  case eqElim _ _ t _ => exact (no_term t).elim
  all_goals simp only [erase] at hp ⊢
  all_goals tauto

theorem cannot_instantiate : ¬ ND.treeDerives S [] (.not (.all (.not .tt))) := by
  have inv : (ND.system S).LocallySound (fun (_ : Unit) => preserves) :=
    fun _ r _ _ ⟨hs, hp, hc⟩ prem => hc ▸ step r.2 hs (hp ▸ prem)
  intro h
  exact Silmaril.Consequence.DerivationSystem.derives_soundFor inv _ _ h ()
    (fun _ hm => (List.not_mem_nil hm).elim) rfl (fun _ hm => (List.not_mem_nil hm).elim) trivial

omit [IsEmpty (S.Op 0)] in
theorem has_constant (h : ND.treeDerives S = consequence S) : Nonempty (S.Op 0) := by
  cases isEmpty_or_nonempty (S.Op 0) with
  | inr hn => exact hn
  | inl he =>
    have valid : consequence S [] (.not (.all (.not .tt))) := fun M _ hn => hn M.nonempty.some trivial
    exact (cannot_instantiate (h.symm ▸ valid)).elim

end Silmaril.Proofs.Logic.Consequence.FirstOrder.Completeness
