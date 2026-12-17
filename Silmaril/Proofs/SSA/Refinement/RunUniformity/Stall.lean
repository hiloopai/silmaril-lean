module

public import Silmaril.SSA.Refinement.RunUniformity.Traces.Thms
public import Silmaril.SSA.PoolTraces.History.Thms

/-!
# A reachable stall in any failing named schedule

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.PoolTraces.MarkBudget

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A]

variable [Infinite A] {S : ActSig.{u}} {W F X : Type u} [NomSepAlg A W] [Nominal A F]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F X}
  [MulAction (FinPerm A) E.Q] {D G : Finset A} {σ : Cfg A S W F X} {q : E.Q}

variable (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (f : F) (p : Part A W F), p ∈ sem f → π • p ∈ sem (π • f))
  (hf : LocalDivergence.FiniteBranching M sem X)

open Sys.MarkBudget (FiniteReps Bounded)

namespace Proofs

open Sys.MarkBudget (Can Many Stall)

variable {s t v : Finset A × Cfg A S W F X × E.Q} {w : List (History.Event E)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem append_word {r : List (History.Event E)}
    (p : History.Along M sem E w s t) (q : History.Along M sem E r t v) :
    History.Along M sem E (w ++ r) s v := by
  induction q with
  | refl => simpa using p
  | step _ e ih => exact .step (ih p) e
  | move a _ e ih => rw [← List.append_assoc]; exact .move a (ih p) e

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem count_word (p : History.Along M sem E w s t) {n : ℕ} (tail : Can (sys M sem E) n t) :
    Can (sys M sem E) (n + w.countP History.Event.mark) s := by
  induction p generalizing n with
  | refl => simpa using tail
  | step _ a ih => exact ih (.pre (.inl a) tail)
  | @move w s t v e _ m ih =>
    have edge : (sys M sem E).move t e.mark v := by
      cases m with
      | mk a b c d f => exact .mk a b.1 c d f
    cases hb : e.mark with
    | false => simpa [List.countP_append, hb] using ih (.pre (.inr ⟨_, edge⟩) tail)
    | true =>
      rw [hb] at edge
      simpa [List.countP_append, hb, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
        ih (.more edge tail)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
private theorem word_of_can {n : ℕ} (h : Can (sys M sem E) n s) :
    ∃ w t, History.Along M sem E w s t ∧ n ≤ w.countP History.Event.mark := by
  induction h with
  | zero => exact ⟨[], _, .refl _, Nat.zero_le _⟩
  | pre e _ ih =>
    obtain ⟨x, r⟩ := History.reach_iff.mp (Relation.ReflTransGen.single e)
    obtain ⟨y, _, h, le⟩ := ih
    exact ⟨_, _, append_word r h, by rw [List.countP_append]; omega⟩
  | more m _ ih =>
    obtain ⟨y, t, path, le⟩ := ih
    cases m with
    | @mk D σ τ q q' B N l p hf he hm hf' hd =>
      let a : History.Event E := ⟨q, B, l, true, q'⟩
      refine ⟨_, _, append_word ((History.Along.refl _).move a (.mk hf ⟨he, rfl⟩ hm hf' hd)) path, ?_⟩
      simpa [a] using Nat.succ_le_succ le

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
/-- Exact word coverage preserves a finite mark count even when the
source itself has no infinitely marked run. -/
theorem can_of_histories {ρ : Cfg A S W F X} (h : History.FiniteInclusion M sem E D σ ρ q)
    {n : ℕ} (yes : Can (sys M sem E) n (D, σ, q)) : Can (sys M sem E) n (D, ρ, q) := by
  obtain ⟨w, ⟨_, _, _⟩, r, le⟩ := word_of_can yes
  obtain ⟨_, _, p⟩ := h.covers _ _ _ _ r
  exact Sys.MarkBudget.can_le (count_word p .zero) (by simpa using le)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] [MulAction (FinPerm A) E.Q] in
theorem many_of_histories {ρ : Cfg A S W F X} (h : History.FiniteInclusion M sem E D σ ρ q)
    (yes : Infs M sem E D σ q) : Many (sys M sem E) (D, ρ, q) := by
  obtain ⟨b, bound⟩ := Sys.MarkBudget.bounded_of_inf yes
  have many := Sys.MarkBudget.many_iff.mpr (fun n => ⟨b, bound n⟩)
  exact fun n => can_of_histories h (many n)

include he hs hf in
theorem trace_stall {more : Tail E} {u : Cursor E} (hw : NomSepAlg.W1 A W)
    (k : Known (along G more) D σ u) (g : Good M sem D σ (E.part u.state))
    (ok : Many (sys M sem (along G more)) (D, σ, u))
    (no : ¬ Infs M sem (along G more) D σ u) :
    Stall (sys M sem (along G more)) (D, σ, u) := by
  apply Sys.MarkBudget.stall_of_failure ok no _ (fun v => v.2.2.pending.length)
  · rintro _ _ ⟨_, _, _⟩
    exact le_rfl
  · rintro _ _ ⟨_, mv, _, _, _⟩
    rcases consumes mv with ⟨_, e, _⟩ | ⟨_, _, _, impossible, _⟩
    · dsimp only; rw [e, List.length_cons]; exact Nat.lt_succ_self _
    · cases impossible
  · rintro ⟨_, _, _⟩ r
    exact (trace_reps he hs hf (Known.reach hw r k) (Good.reach r g)).1

end Proofs

end SSA.Pool.PoolTraces.MarkBudget
