module

public import Silmaril.Proofs.SSA.Refinement.Observations.Blocked

/-! Why arbitrary tests need not survive replacement in Krishnaswami's pool. -/

public section

namespace SSA.Refinement.Observations.Proofs

open Pool SepAlg Nom Machine.DetCounter
open scoped ProdAlg
open Examples
attribute [local instance] Examples.parts Examples.tokens

variable {d f : Program} {E : Pool.Env ℕ World PUnit PUnit} {D : Finset ℕ}
  {σ : Config} {q : E.Q} {t : ℕ} {T : Tbl ℕ World PUnit} {o : Option PUnit}

-- Two blocked takes have the same environment moves. A test inspecting a
-- result in the pool's own outbox never fires on either singleton.
theorem wait_order (hd : Supports (↑D : Set ℕ) d) (hf : Supports (↑D : Set ℕ) f) :
    Order (mach ℕ) sem {dead, outTest} (fun _ => ∅) D (wait d) (wait f) owned := by
  refine ⟨wait_le hd (wait_safe hf), ?_⟩
  rintro E _ B q t T o _ _ _ _ P hP q' ⟨B', τ, hr, _, _, test⟩
  obtain ⟨v, run, r⟩ := (wait_sim (f := wait f)).reach .mk hr
  cases r with
  | mk =>
    rcases hP with rfl | rfl
    · refine ⟨_, _, run, Finset.singleton_ne_empty _, one_not_bot (Ne.symm (Tree.bot_ne_node _ _)), ?_⟩
      rintro _ (hs | ⟨b, hm⟩)
      · exact wait_no_step rfl hs
      · obtain ⟨_, _, _, mv⟩ := copy_move hm (wait d)
        exact test _ (.inr ⟨b, mv⟩)
    · exact (test.2.1 rfl).elim

theorem out_separates : Separates {dead, outTest} := by
  constructor
  · exact fun _ _ _ => ⟨dead, .inl rfl, trivial⟩
  · rintro _ (rfl | rfl) _ _ _ _ _ h
    · exact h
    · exact h.1

private theorem fit_withResult : Fits sem (withResult d) (idle.part PUnit.unit) := by
  let σ : Config := Cfg.one Tbl.nil 0 d owned none
  obtain ⟨z, hf⟩ := test_fit (d := d)
  refine ⟨z, ?_, hf.agree, hf.good, ?_⟩
  · have hn : Slot.out 1 ∉ σ.slots := by simp [σ, Cfg.one]
    rw [withResult, Cfg.slots_putOut, Cfg.part_putOut]
    refine .insert hn (BigJoin.congr ?_ hf.prod) ?_
    · intro j hj
      have ne : j ≠ Slot.out 1 := fun e => hn (e ▸ hj)
      exact (Function.update_of_ne ne _ _).symm
    · rw [Function.update_self]
      exact join_comm (join_emp z)
  · change Disjoint ({0} : Finset ℕ) (insert 1 ∅)
    simp

theorem withResult_start :
    Known idle {0, 1} (withResult (wait ⊥)) PUnit.unit ∧
    GoodRev (mach ℕ) sem {0, 1} (withResult (wait ⊥)) (idle.part PUnit.unit) := by
  have safe := wait_safe (D := {0, 1}) (d := ⊥) (fun π _ => Tree.smul_bot π)
  have hk := test_start.known safe.supports
  refine ⟨⟨hk.env, ?_, hk.state⟩, fit_withResult, ?_⟩
  · exact Cfg.supports_putOut hk.pool (by simp) (fun _ _ => rfl)
      (supports_iff_supp.mpr (by simp [supp_emp]))
  · intro i c p ht
    exact (safe.good_one test_fit).safe i c p ht

private theorem replace_withResult :
    (withResult d).setThr 0 f owned = withResult f := by
  change ((Cfg.one Tbl.nil 0 d owned none).setThr 0 f owned).putOut 1 PUnit.unit emp = _
  rw [Cfg.one_setThr']
  rfl

theorem bad_replacement :
    ¬ PoolOrder (mach ℕ) sem {dead, outTest} idle {0, 1} (withResult (wait ⊥))
      ((withResult (wait ⊥)).setThr 0 (wait (Tree.ret PUnit.unit)) owned) .unit := by
  intro h
  rw [replace_withResult] at h
  have src : At (mach ℕ) sem outTest idle {0, 1} (withResult (wait ⊥)) .unit .unit :=
    ⟨_, _, .refl _, Finset.singleton_ne_empty 0,
      one_not_bot (T := Tbl.nil) (o := none) (Ne.symm (Tree.bot_ne_node _ _)),
      still_disabled rfl, Finset.singleton_ne_empty 1, FMap.val_single_self _ _⟩
  obtain ⟨_, τ, hr, _, _, _, _, entry⟩ := h.extra outTest (.inr rfl) _ src
  rcases hr.cases_head with eq | ⟨_, tr, _⟩
  · have e : withResult (wait (Tree.ret PUnit.unit)) = τ := congrArg (fun v => v.2.1) eq
    rw [← e] at entry
    have same := (Prod.mk.inj (Option.some.inj ((FMap.val_single_self _ _).symm.trans entry))).1
    exact Tree.bot_ne_ret _ (congrFun (Tree.node_inj same) PUnit.unit).symm
  · exact still_disabled rfl _ tr

theorem obstruction :
    Separates {dead, outTest} ∧ ¬ Factors {dead, outTest} ∧
    Order (mach ℕ) sem {dead, outTest} (fun _ => ∅) ∅ (wait ⊥) (wait (Tree.ret PUnit.unit)) owned ∧
    Known idle {0, 1} (withResult (wait ⊥)) PUnit.unit ∧
    GoodRev (mach ℕ) sem {0, 1} (withResult (wait ⊥)) (idle.part PUnit.unit) ∧
    (withResult (wait ⊥)).pool.val 0 = some (wait ⊥, owned) ∧
    ¬ PoolOrder (mach ℕ) sem {dead, outTest} idle {0, 1} (withResult (wait ⊥))
      ((withResult (wait ⊥)).setThr 0 (wait (Tree.ret PUnit.unit)) owned) .unit := by
  have h := wait_order (D := ∅) (d := ⊥) (fun π _ => Tree.smul_bot π) ret_safe.supports
  obtain ⟨hk, hg⟩ := withResult_start
  have ht : (withResult (wait ⊥)).pool.val 0 = some (wait ⊥, owned) := FMap.val_single_self _ _
  refine ⟨out_separates, fun hf => ?_, h, hk, hg, ht, bad_replacement⟩
  exact bad_replacement (h.replace tok_w1 mach_persAct mach_equivariant mach_noInvent
    sem_equivariant hf (Finset.empty_subset _) ht hk hg (stopOk_empty _))

end SSA.Refinement.Observations.Proofs
