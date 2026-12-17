module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Spin

/-!
# Recurrence with an active detached child

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.Detached

open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.RunLimit
open Nom Pool SepAlg
open SplitJoin (Owned emptyPost)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

private abbrev running := spin Unit
private abbrev spawn := launch fun _ => running
private abbrev detach (a : ℕ) : (thr ℕ).Tr Unit := Tree.node ⟨.inr .detach, a⟩ (fun _ => running)

private theorem loop_running (a : Unit) : Tree.dagger target (.inr a) = running := by
  apply eq_spin
  conv_lhs => rw [Tree.dagger_fix, target, body, bind_tick, Tree.ret_bind]
  rfl

theorem loop_spawn (a : Unit) : Tree.dagger target (.inl a) = launch (fun _ => spin Unit) := by
  erw [Tree.dagger_fix, target, body, bind_launch]
  refine congrArg _ (funext fun _ => ?_)
  rw [Tree.ret_bind]
  exact loop_running _

/-- All peers are spinning. The main thread has at most two
configuration-changing steps left. -/
private def Phase (t : ℕ) (m : ℕ) (σ : Config) : Prop :=
  ∀ u c p, σ.pool.val u = some (c, p) → c = running ∨
    u = t ∧ ((m = 2 ∧ c = spawn) ∨ (m = 1 ∧ ∃ a, c = detach a))

private theorem phase_step {σ ρ : Config} {t m : ℕ} (h : Phase t m σ)
    {g u B N} (st : Step (model ℕ).Mt (thr ℕ).sem σ g u B N ρ) :
    σ = ρ ∨ ∃ k < m, Phase t k ρ := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp st.mem_pool
  rcases h _ _ _ ht with rfl | ⟨eq, (⟨rfl, rfl⟩ | ⟨rfl, a, rfl⟩)⟩
  · have node := ht
    erw [running, spin_eq Unit] at node
    obtain ⟨_, _, _, _, _, _, join, move, same, _, rfl⟩ := st.base_inv node
    rw [flip_world move] at same
    have id := join_cancel same join.1
    rw [id]
    exact .inl (Cfg.setThr_self ht).symm
  · subst u
    obtain ⟨pc, _, pv, _, a, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := st.fork_inv ht
    right
    refine ⟨1, by decide, fun v d r hv => ?_⟩
    change ((σ.pool.insert a (running, pc)).insert t (detach a, pv)).val v = _ at hv
    by_cases vt : v = t
    · subst v
      rw [FMap.val_insert_self] at hv
      exact .inr ⟨rfl, .inr ⟨rfl, a, (Prod.mk.inj (Option.some.inj hv)).1.symm⟩⟩
    rw [FMap.val_insert_of_ne _ vt] at hv
    by_cases va : v = a
    · subst v
      rw [FMap.val_insert_self] at hv
      exact .inl (Prod.mk.inj (Option.some.inj hv)).1.symm
    rw [FMap.val_insert_of_ne _ va] at hv
    exact .inl ((h v d r hv).resolve_right fun bad => vt bad.1)
  · subst u
    obtain ⟨pv, _, _, _, _, rfl⟩ := st.detach_inv ht
    right
    refine ⟨0, by decide, fun v d r hv => ?_⟩
    change (σ.pool.insert t (running, pv)).val v = _ at hv
    by_cases vt : v = t
    · subst v
      rw [FMap.val_insert_self] at hv
      exact .inl (Prod.mk.inj (Option.some.inj hv)).1.symm
    rw [FMap.val_insert_of_ne _ vt] at hv
    exact .inl ((h v d r hv).resolve_right fun bad => vt bad.1)

theorem recurrent (x : State Unit) (p : Owned) (D : Finset ℕ) :
    Pool.RunLimit.RecurrentAt (model ℕ).Mt (thr ℕ).sem D (Tree.dagger target x) p := by
  classical
  intro E _ V q t L o _ _ _ z K path reach steps
  let U := sys (model ℕ).Mt (thr ℕ).sem E
  have advance : ∀ a b m, U.step a b → Phase t m a.2.1 →
      a.2.1 = b.2.1 ∨ ∃ k < m, Phase t k b.2.1 := by
    rintro _ _ _ ⟨_, st, _⟩ hm
    exact phase_step hm st
  have closed : ∀ {a b}, U.Reach a b → (∃ m, Phase t m a.2.1) → ∃ m, Phase t m b.2.1 := by
    intro a b r h
    induction r with
    | refl => exact h
    | tail _ e ih =>
      obtain ⟨m, hm⟩ := ih
      rcases e with st | ⟨_, _, _, mv, _, _⟩
      · rcases advance _ _ m st hm with e | ⟨k, _, hk⟩
        · exact ⟨m, e ▸ hm⟩
        · exact ⟨k, hk⟩
      · exact ⟨m, fun u c r hu => hm u c r (mv.pool_eq ▸ hu)⟩
  have start : Phase t 2 (Cfg.one L t (Tree.dagger target x) p o) := by
    intro u c r ht
    change (FMap.single t _).val u = _ at ht
    by_cases eq : u = t
    swap
    · rw [FMap.val_single_of_ne eq] at ht
      cases ht
    subst u
    rw [FMap.val_single_self] at ht
    rw [← (Prod.mk.inj (Option.some.inj ht)).1]
    cases x with
    | inl a => exact .inr ⟨rfl, .inl ⟨rfl, loop_spawn a⟩⟩
    | inr a => exact .inl (loop_running a)
  obtain ⟨m, first⟩ := closed reach ⟨2, start⟩
  have existsPhase : ∃ k, ∃ i, Phase t k (path i) := ⟨m, 0, first⟩
  obtain ⟨i, last⟩ := Nat.find_spec existsPhase
  have same : ∀ n, path (i + n) = path i := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rcases advance _ _ _ (steps (i + n)) (ih.symm ▸ last) with eq | ⟨k, lt, hk⟩
      · exact eq.symm.trans ih
      · exact (Nat.find_min existsPhase lt ⟨i + n + 1, hk⟩).elim
  exact ⟨i, fun m => ⟨i + m, by omega, 1, (one_smul _ _).trans (same m)⟩⟩

end Proofs
end
end SSA.Designated.SC.Std.Detached
