module

public import Silmaril.SSA.PoolBisimCounter.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed6.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolFork.Thms
import Silmaril.Proofs.SSA.PoolBisimCounter.Actions

/-! New separation proof using Neel Krishnaswami's pool with parts and run tokens. -/

public section

namespace Silmaril.Proofs.SSA.PoolBisimCounter

open _root_.SSA Nom SepAlg Silmaril.SSA.PoolBisimCounter
open scoped ProdAlg

theorem precise (φ : Unit) : Precise sem φ :=
  fun _ _ _ hp hp' _ _ => (Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hp').symm

theorem sem_smul (π : FinPerm ℤ) (φ : Unit) (p : Share) (hp : p ∈ sem φ) :
    π • p ∈ sem (π • φ) := by
  change p = emp at hp
  change π • p = emp
  rw [hp, NomSepAlg.smul_emp]

/-- No postcondition can make the child safe on the part demanded by the fork. -/
theorem not_safe (mode : Halt) (parent : Thread) (D : Finset ℤ) (p : Share)
    (Q : Finset ℤ → Set (Unit × Share)) (Sp : Finset ℤ → Set Share) :
    ¬ (machine mode).SafeD sem Q Sp D (spawn parent) p := by
  intro hs
  obtain ⟨_, pc, pp, hpc, _, h⟩ := hs.unfold.fork () () _ rfl
  change pc = emp at hpc
  subst pc
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have hc := (h a ha).1
  exact (hc.unfold.base .check () _ rfl 0 0 rfl).1 rfl

private abbrev Config := Pool.Cfg ℤ sig ℕ Unit Unit

variable {mode : Halt} {D : Finset ℤ} {σ : Pool.Cfg ℤ sig ℕ Unit Unit} {z p : Share} {t : ℤ}

private theorem start_fits (parent : Thread) :
    Pool.FitsAt sem (Pool.Cfg.closed 0 (spawn parent) emp) emp emp :=
  Pool.fitsAt_closed (join_emp (emp : Share))

/-- Lift an additive change on the whole to the acting thread's part.
The proof also keeps the whole and all tokens consistent for the next step. -/
private theorem advance {k : Op} {next : Thread} {n : ℕ}
    (hf : Pool.FitsAt sem σ emp z) (ht : σ.pool.val t = some (perform k next, p))
    (ha : (machine mode).ActStep ⟨k, ()⟩ z.1 ∅ () (z.1 + n)) :
    ∃ D', Pool.GStep (machine mode) sem emp D σ ∅ D' (σ.setThr t next (p.1 + n, p.2)) ∧
      Pool.FitsAt sem (σ.setThr t next (p.1 + n, p.2)) emp (z.1 + n, z.2) := by
  obtain ⟨e, he, hj⟩ := hf.prod.take (Pool.Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Pool.Cfg.part_thr_of ht] at hj
  have hj' : Join (p.1 + n) e.1 (z.1 + n) := by
    change (p.1 + n) + e.1 = z.1 + n
    rw [Nat.add_right_comm, show p.1 + e.1 = z.1 from hj.1]
  exact ⟨_, .mk hf (.base ht he hj ha hj') (Finset.disjoint_empty_left _),
    (Pool.fitsAt_base hf ht he hj hj' next).2⟩

private theorem grow_then_check {a : ℤ} (ha : a ≠ 0)
    (hf : Pool.FitsAt sem σ emp z)
    (ht : σ.pool.val 0 = some (growing, p)) (hc : σ.pool.val a = some (child, emp)) :
    Pool.DivG (machine mode) sem emp D σ := by
  have hg : (machine mode).ActStep ⟨.grow, ()⟩ z.1 ∅ () (z.1 + 1) :=
    ⟨_, rfl, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  obtain ⟨D₁, hs, hf₁⟩ := advance (D := D) hf ht hg
  have hc₁ : (σ.setThr 0 waiting (p.1 + 1, p.2)).pool.val a = some (child, emp) := by
    simpa only [Pool.Cfg.setThr, FMap.val_insert_of_ne _ ha] using hc
  have hok : (machine mode).ActStep ⟨.check, ()⟩ (z.1 + 1) ∅ () (z.1 + 1 + 0) :=
    ⟨_, rfl, rfl, Finset.empty_subset _, Finset.disjoint_empty_left _⟩
  obtain ⟨D₂, hs', _⟩ := advance (D := D₁) (n := 0) hf₁ hc₁ hok
  apply Pool.DivG.step hs
  apply Pool.DivG.step hs'
  exact ⟨fun _ τ => τ.AtBot, ⟨a, _, FMap.val_insert_self _ _ _⟩, fun _ _ hb => .inl hb⟩

theorem left_divAt (mode : Halt) (D : Finset ℤ) :
    Pool.DivAt (machine mode) sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 (spawn growing) emp) () () := by
  apply Pool.divAt_still_iff.mpr
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert 0 D)
  have ha0 : a ≠ 0 := fun e => ha (e ▸ Finset.mem_insert_self _ _)
  let σ : Config := Pool.Cfg.closed 0 (spawn growing) emp
  have hf := start_fits growing
  have ht : σ.pool.val 0 = some (spawn growing, emp) := FMap.val_single_self _ _
  let h := hdl ℕ a ()
  let τ := (((σ.setThr a child emp).withTbl (σ.toTbl.thIns a ((), .running))).setThr 0 growing h).setTok a ()
  have hs : Pool.Step (machine mode) sem σ emp 0 {a} {a} τ := by
    refine .fork ht (precise ()) (show emp ∈ sem () from rfl) (join_emp emp)
      ?_ ?_ (.fork a () rfl (join_comm (join_emp h))) hf.prod ?_
    · simpa [σ, Pool.Cfg.closed] using ha0
    · exact Finset.notMem_empty _
    · exact Finset.notMem_empty _
  have hd : Disjoint {a} (D ∪ supp (𝔸 := ℤ) (0 : ℕ)) := by
    simpa [supp_state] using (fun hD => ha (Finset.mem_insert_of_mem hD))
  apply Pool.DivG.step (Pool.GStep.mk hf hs hd)
  obtain ⟨z, hz⟩ := hs.fits ⟨_, hf⟩
  exact grow_then_check ha0 hz (FMap.val_insert_self _ _ _)
    ((FMap.val_insert_of_ne _ ha0 _).trans (FMap.val_insert_self _ _ _))

/- With only halt and check at whole zero there is neither a bottom
nor a next step. This excludes infinite executions as well as finite ones. -/
private theorem stalled (hf : Pool.FitsAt sem σ emp z) (hz : z.1 = 0)
    (ht : ∀ t ∈ σ.pool.dom, ∃ k next p, (k = Op.halt ∨ k = Op.check) ∧
      σ.pool.val t = some (perform k next, p)) :
    ¬ Pool.DivG (machine mode) sem emp D σ := by
  rintro ⟨I, hi, progress⟩
  rcases progress _ _ hi with ⟨t, p, hb⟩ | ⟨B, D', σ', hs, _⟩
  · obtain ⟨k, next, p', _, hn⟩ := ht t (FMap.mem_dom_of_eq_some hb)
    exact Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj (hb.symm.trans hn)))
  · cases hs with
    | mk _ hs _ =>
      obtain ⟨k, next, p, hk, hn⟩ := ht _ hs.mem_pool
      obtain ⟨e, v, b, w', h', he, hj, ha, hj', _⟩ := hs.base_inv hn
      have hv := (Pool.fitsAt_base hf hn he hj hj' next).1
      rw [hv, hz] at ha
      rcases hk with rfl | rfl
      · exact halt_no_step mode ha
      · obtain ⟨O, ho, _⟩ := ha
        cases ho

theorem right_not_divAt (mode : Halt) (D : Finset ℤ) :
    ¬ Pool.DivAt (machine mode) sem (Pool.Env.still Unit emp) D
      (Pool.Cfg.closed 0 (spawn waiting) emp) () () := by
  rw [Pool.divAt_still_iff]
  let σ : Config := Pool.Cfg.closed 0 (spawn waiting) emp
  have ht : σ.pool.val 0 = some (spawn waiting, emp) := FMap.val_single_self _ _
  have only : ∀ t ∈ σ.pool.dom, t = 0 := by simp [σ, Pool.Cfg.closed]
  rintro ⟨I, hi, progress⟩
  rcases progress _ _ hi with ⟨t, p, hb⟩ | ⟨B, D', τ, hs, hi'⟩
  · obtain rfl := only t (FMap.mem_dom_of_eq_some hb)
    exact Tree.bot_ne_node _ _ (congrArg Prod.fst (Option.some.inj (hb.symm.trans ht)))
  · cases hs with
    | mk _ hs _ =>
      obtain rfl := only _ hs.mem_pool
      obtain ⟨z, hf, hz⟩ := hs.fitsAt_fst (start_fits waiting) (Pool.not_base_node ht)
      refine stalled hf hz ?_ ⟨I, hi', progress⟩
      obtain ⟨pc, pp, pp', _, a, T, _, _, _, _, _, _, _, _, _, _, rfl⟩ := hs.fork_inv ht
      intro t hm
      by_cases h0 : t = 0
      · subst t
        exact ⟨.halt, _, pp', .inl rfl, FMap.val_insert_self _ _ _⟩
      · have he : t = a := by
          simpa [Pool.Cfg.setThr, Pool.Cfg.setTok, Pool.Cfg.withTbl, Pool.Cfg.closed, h0] using hm
        subst t
        exact ⟨.check, _, pc, .inr rfl,
          (FMap.val_insert_of_ne _ h0 _).trans (FMap.val_insert_self _ _ _)⟩

theorem not_showsLe (mode : Halt) (s : Finset ℤ) :
    ¬ Pool.ShowsLe (machine mode) sem s (spawn growing) (spawn waiting) emp := by
  intro hs
  let D := insert 0 s
  have he : supp (𝔸 := ℤ) (emp : Share) ⊆ D := by simp [NomSepAlg.supp_emp]
  exact right_not_divAt mode D (hs.divAt (Pool.Env.still Unit emp) D () 0 _ none
    (Finset.subset_insert _ _) (Pool.start_still he (Finset.mem_insert_self _ _) he)
    (fun _ => rfl) ⟨_, start_fits growing⟩ () (left_divAt mode D))

end Silmaril.Proofs.SSA.PoolBisimCounter
