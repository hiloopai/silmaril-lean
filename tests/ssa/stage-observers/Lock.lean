module

import Silmaril.SSA.StageObservers.Thms
import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Thms
import Silmaril.SSA.Krishnaswami.Par.ActsLoop.Thms
import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolValidNode.Thms

/-! Non-vacuity of the residual condition. Use the public LockBudget
loop and observer on Neel Krishnaswami's standard heap. -/

namespace SSA.Pool.StageObservers.Lock

open Nom SepAlg UniformSwap
open SSA.Designated.SC.Std
open LockBudget
open scoped Pointwise ProdAlg
noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

abbrev V := Finset ℕ × Config × Phase
abbrev startState : V := (names, atStage .extra, .wait)
abbrev rest := peers (model ℕ).Mt (thr ℕ).sem observer 2

private def Solo (σ : Config) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → t = 2 ∧ ForkFree c

private theorem solo_step {σ σ' : Config} {g i B N} (h : Solo σ)
    (st : Step (model ℕ).Mt (thr ℕ).sem σ g i B N σ') : Solo σ' := by
  have no P Q κ p (hit : σ.pool.val i = some (Tree.node ⟨.inr .fork, (P, Q)⟩ κ, p)) : False :=
    (Machine.Acts.node (h _ _ _ hit).2).1 rfl
  intro j c p hit
  have only {k} (old : k ∈ σ.pool.dom) : k = 2 := by
    obtain ⟨⟨_, _⟩, v⟩ := FMap.mem_dom_iff.mp old
    exact (h _ _ _ v).1
  have same := only (st.pool_dom_of_not_fork no (FMap.mem_dom_of_eq_some hit))
  refine ⟨same, ?_⟩
  have eq : j = i := same.trans (only st.mem_pool).symm
  clear same
  subst j
  cases st with
  | fork v => exact (no _ _ _ _ v).elim
  | ret | stop | stopRest => simp [Cfg.dropThr, Cfg.dropTok, Cfg.putOut, Cfg.setRest] at hit
  | base v | join v | detach v | newlock v | acquire v | release v | destroy v =>
    simp only [Cfg.setThr, FMap.val_insert_self, Option.some.injEq, Prod.mk.injEq] at hit
    rw [← hit.1]
    exact (Machine.Acts.node (h _ _ _ v).2).2 _

private theorem solo {v : V} (r : system.Reach startState v) : Solo v.2.1 := by
  induction r with
  | refl =>
    intro i c p hit
    have same : i = 2 := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hit)
    subst i
    have orig : (atStage .extra).pool.val 2 = some (LockBudget.run .extra, share false) := FMap.val_single_self ..
    have eq : c = LockBudget.run .extra := congrArg Prod.fst (Option.some.inj (hit.symm.trans orig))
    rw [eq]
    exact ⟨rfl, Machine.Acts.dagger forkFree .extra⟩
  | tail _ edge ih =>
    rcases edge with hs | ⟨_, hm⟩
    · cases hs with | mk _ st _ => exact solo_step ih st
    · cases hm with | mk _ _ mv _ _ => unfold Solo at *; rw [mv.pool_eq]; exact ih

-- After a read, the observer must put zero back before it can read
-- again. While it waits, there can be no available one.
private def Spent (s : V) : Prop :=
  s.2.2 = .wait → ∀ φ, s.2.1.lk.val 0 ≠ some (φ, .free (data (.num 1)))

private theorem move_spent {v w : V} {b : Bool} (mv : rest.move v b w) :
    Spent w ∧ (Spent v → b = false) := by
  cases mv with
  | @mk _ σ _ _ _ _ _ _ _ _ obs mv _ _ =>
    cases obs.2.2 with
    | clear => exact ⟨(fun h => nomatch h), fun _ => rfl⟩
    | read =>
      refine ⟨(fun h => nomatch h), fun no => ?_⟩
      cases mv with
      | node side _ =>
        cases side with
        | node _ act =>
          obtain ⟨_, _, _, _, _, key, _⟩ := act.acquire_inv
          exact (no rfl _ key).elim
    | unlock =>
      refine ⟨?_, fun _ => rfl⟩
      cases mv with
      | node side _ =>
        cases side with
        | node _ act =>
          obtain ⟨cl, _, _, _, _, _, _, _, _, rfl⟩ := act.release_inv
          intro _ φ one
          have zero := FMap.val_insert_self σ.lk 0 (cl.fml, LockE.free (data (.num 0)))
          have eq := LockE.free.inj (congrArg Prod.snd (Option.some.inj (zero.symm.trans one)))
          cases (SSA.Std.single_inj (congrArg Prod.fst eq)).2

private theorem noSecond {v : V} (here : Solo v.2.1) (spent : Spent v) : ¬ rest.Inf v := by
  intro inf
  obtain ⟨u, _, before, mark, _⟩ := inf.unfold
  have walk {w : V} (path : rest.Reach v w) : Solo w.2.1 ∧ Spent w := by
    induction path with
    | refl => exact ⟨here, spent⟩
    | tail _ tr ih =>
      rcases tr with hs | ⟨_, hm⟩
      · obtain ⟨i, other, mem⟩ := PeerStep.has_peer hs
        obtain ⟨⟨_, _⟩, val⟩ := FMap.mem_dom_iff.mp mem
        exact (other (ih.1 _ _ _ val).1).elim
      · refine ⟨?_, (move_spent hm).1⟩
        cases hm with
        | mk _ _ mv _ _ => unfold Solo at *; rw [mv.pool_eq]; exact ih.1
  cases (move_spent mark).2 (walk before).2

/-- There really are marked runs that need the principal after every
prefix, even for a noncollecting observer and a valid singleton. -/
theorem necessary : Noncollecting observer ∧ system.Inf startState ∧
    NeedsPrincipal (model ℕ).Mt (thr ℕ).sem observer 2 startState := by
  refine ⟨?_, (separated names).1, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ h
    cases h.2.2
  intro v reach marks
  obtain ⟨_, w, before, mark, tail⟩ := marks.unfold
  obtain ⟨_, path, rfl⟩ := sim_peers.reach rfl (before.trans (.move mark))
  exact noSecond (solo (reach.trans path)) (move_spent mark).1 tail

end
end SSA.Pool.StageObservers.Lock
