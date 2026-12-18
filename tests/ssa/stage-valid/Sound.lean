module

import Silmaril.SSA.StageValid.Feedback.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.SSA.KrishnaswamiDec16.Std.Thr.Thms
import all tests.ssa.«stage-valid».Fork
import all tests.ssa.«stage-link».Binding
import all tests.ssa.«stage-link».Suffix

/-! On the same standard heap, let the child return. The one-thread
start remains sound, but the reachable suffix can refill the outbox. -/

namespace SSA.Pool.StageValid.Client.Fork

open SSA.Pool.StageLink.Binding

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open scoped ProdAlg
noncomputable section

local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

private def Heads (σ : Cfg ℕ S (Heap ℕ) (Std.Fml ℕ) Z) : Prop :=
  ∀ i c p, σ.pool.val i = some (c, p) → c = launch parent ∨ c = parent

private theorem Heads.step {σ σ'} {g : R} {i b n}
    (h : Heads σ) (st : Step M Std.Fml.sem σ g i b n σ') : Heads σ' := by
  obtain ⟨⟨c, p⟩, hi⟩ := FMap.mem_dom_iff.mp st.mem_pool
  rcases h i c p hi with rfl | rfl
  · obtain ⟨pc, _, pp, _, a, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := st.fork_inv hi
    intro j d q hd
    change ((σ.pool.insert a (parent, pc)).insert i (parent, pp)).val j = some (d, q) at hd
    by_cases e : j = i
    · subst j
      rw [FMap.val_insert_self] at hd
      exact .inr (congrArg Prod.fst (Option.some.inj hd.symm))
    rw [FMap.val_insert_of_ne _ e] at hd
    by_cases ea : j = a
    · subst j
      rw [FMap.val_insert_self] at hd
      exact .inr (congrArg Prod.fst (Option.some.inj hd.symm))
    rw [FMap.val_insert_of_ne _ ea] at hd
    exact h _ _ _ hd
  · obtain ⟨_, _, rfl⟩ := st.ret_inv hi
    intro j d q hd
    change (σ.pool.erase i).val j = some (d, q) at hd
    by_cases e : j = i
    · subst j
      simp at hd
    rw [FMap.val_erase_of_ne _ e] at hd
    exact h _ _ _ hd

private theorem heads {v} (h : (sys M Std.Fml.sem L).Reach (entry parent) v) : Heads v.2.1 := by
  induction h with
  | refl =>
    intro i c p hi
    have e : i = 0 := Finset.mem_singleton.mp (FMap.mem_dom_of_eq_some hi)
    subst i
    have head : (pool parent).pool.val 0 = some (launch parent, emp) := FMap.val_single_self ..
    exact .inl (congrArg Prod.fst (Option.some.inj (hi.symm.trans head)))
  | tail _ tr ih =>
    rcases tr with step | ⟨_, move⟩
    · cases step with | mk _ st _ => exact ih.step st
    · cases move with
      | mk _ _ m _ _ =>
        unfold Heads at *
        rw [m.pool_eq]
        exact ih

private theorem noFault {v} (h : (sys M Std.Fml.sem L).Reach (entry parent) v) :
    ¬ LFault M Std.Fml.sem v.1 v.2.1 := by
  rintro ⟨i, c, p, ht, hf⟩
  rcases heads h i c p ht with rfl | rfl
  · cases hf <;> cases Tree.node_act_inj ‹launch parent = Tree.node _ _›
    have hn : ¬ (Precise Std.Fml.sem φ ∧ ∃ a b : R, a ∈ Std.Fml.sem φ ∧ Join a b p) := by assumption
    exact hn ⟨Std.precise φ, emp, p, empty, join_comm (join_emp p)⟩
  · cases hf <;> exact Tree.ret_ne_node _ _ _ ‹parent = Tree.node _ _›

private theorem sup : Supports (↑D : Set ℕ) (launch parent) :=
  launchSup (fun π => Tree.smul_ret π _)

private theorem sound : Sound M Std.Fml.sem L (entry parent) :=
  Sound.of_known Heap.w1 (start.known sup) ⟨_, part.symm ▸ fits _⟩ (fun _ hr => noFault hr)

/-- An actual fork, principal return and collection leave an empty outbox.
One step of the child refills it despite soundness from the single-thread start. -/
theorem soundRefills :
    Sound M Std.Fml.sem L (entry parent) ∧
    (sys M Std.Fml.sem L).Reach (entry parent) (taken parent) ∧
    (rest parent).out = FMap.empty ∧
    ∃ v, (sys M Std.Fml.sem L).step (taken parent) v ∧ v.2.1.out.val 1 = some (answer, emp) := by
  have hr := (returnedHandle parent).tail (.inr ⟨false, collection sup⟩)
  refine ⟨sound, hr, FMap.ext_val (funext fun i => ?_), ?_⟩
  · by_cases hi : i = 0 <;> simp [rest, out, raised, Cfg.dropTok, Cfg.dropOut, Cfg.putOut,
      Cfg.dropThr, Cfg.setTok, Cfg.setThr, Cfg.withTbl, pool, Cfg.one, hi]
  obtain ⟨w, hw⟩ := (sound.reach hr).here.fits
  exact ⟨_, EStep.mk hw (.ret (untouched parent)) (Finset.disjoint_empty_left _), FMap.val_insert_self ..⟩

/-- No choice of return postcondition makes this a valid nonstopping round. -/
theorem invalid (P : Finset ℕ → Set (Z × R)) :
    ¬ ValidRuns M Std.Fml.sem P (fun _ => ∅) D (launch parent) emp := by
  intro v
  have valid := v.valid Heap.w1 subset_rfl start (stopOk_empty _) ⟨_, part.symm ▸ fits _⟩
  obtain ⟨_, hr, _, _, st, result⟩ := soundRefills
  exact Nat.one_ne_zero ((valid.okAt (hr.tail (.inl st))).out _ _ _ result).1

end
end SSA.Pool.StageValid.Client.Fork
