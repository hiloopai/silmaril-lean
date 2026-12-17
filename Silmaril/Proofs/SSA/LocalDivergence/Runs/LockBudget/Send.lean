module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Facts
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Start

/-!
# Scheduling the thread up to a visible signal

Independent test of compactness for **Neel Krishnaswami**,
*ssa-v2*, `notes/concurrent/refinement.md` §4.15 (O) at
`014e1d3abdbd796da37553646f2c993516745ff8`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.LockBudget

open Nom SepAlg Pool PoolTraces
open SplitJoin (Owned)
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] SplitJoin.nominalFormula SplitJoin.nominalTokens SplitJoin.sepOwned

namespace Proofs

abbrev one (T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml) (c : (thr ℕ).Tr Unit) (p : Owned) : Config :=
  Cfg.one T 2 c p none

abbrev signal := (heldTbl (W := Heap ℕ) 0 predicate).lkIns 0 (predicate, .free (data (.num 1)))
abbrev locked := table.lkIns 0 (predicate, .held)

private theorem act {σ ρ : Config} {N} (fit : Fits (thr ℕ).sem σ (share false))
    (h : Step (model ℕ).Mt (thr ℕ).sem σ (share false) 2 ∅ N ρ) (D : Finset ℕ) :
    ∃ V, system.step (D, σ, .wait) (V, ρ, .wait) ∧ Fits (thr ℕ).sem ρ (share false) := by
  obtain ⟨z, hz⟩ := fit
  exact ⟨_, .mk hz h (by simp), h.fits ⟨_, hz⟩⟩

theorem fit_stage (s : Stage) : Fits (thr ℕ).sem (atStage s) (share false) := fits_one_iff.mp fits

theorem select (n : ℕ) (D : Finset ℕ) (opt : Bool) :
    ∃ V, system.step (D, atStage (.count n), .wait)
      (V, atStage (if opt then .count (n + 1) else .spend n), .wait) := by
  let σ := atStage (.count n)
  let s := (model ℕ).flipS
  obtain ⟨_, fit⟩ := fit_stage (.count n)
  have h : σ.pool.val 2 = some (run (.count n), share false) := FMap.val_single_self _ _
  obtain ⟨g, parts, j⟩ := fit.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some h))
  rw [Cfg.part_thr_of h] at j
  have st : ∀ w, (model ℕ).Mt.ActStep s.ch w ∅ (if opt then s.l else s.r) w := by
    intro w
    refine ⟨_, s.step_eq w, ?_, Finset.empty_subset _, by simp⟩
    cases opt
    · exact .inr rfl
    · exact .inl rfl
  have node := h
  rw [count_eq] at node
  have step := Step.base (sem := (thr ℕ).sem) node parts j (st _) j.1
  let u := run (if opt then .count (n + 1) else .spend n)
  have e : Sum.elim (fun _ => run (.count (n + 1))) (fun _ => run (.spend n))
      (if opt then s.l else s.r) = u := by cases opt <;> rfl
  erw [e] at step
  obtain ⟨V, a, _⟩ := act (fit_stage _) step D
  refine ⟨V, ?_⟩
  have next : σ.setThr 2 u (share false) = one table u (share false) := one_setThr table ..
  erw [next] at a
  exact a

theorem send_block (n : ℕ) (D : Finset ℕ) :
    ∃ V, system.SReach (D, atStage (.spend (n + 1)), .wait)
      (V, one signal (run (.spend n)) (share false), .wait) ∧
      Fits (thr ℕ).sem (one signal (run (.spend n)) (share false)) (share false) := by
  let c := run (.spend n)
  let σ := atStage (.spend (n + 1))
  let w := one locked (setOne (releaseN 0 c)) (holding (.num 0))
  let r := one locked (releaseN 0 c) (holding (.num 1))
  have e : σ.pool.val 2 = some (send c, share false) := by
    rw [show send c = run (.spend (n + 1)) from (spend_eq n).symm]
    exact FMap.val_single_self _ _
  have start : Step (model ℕ).Mt (thr ℕ).sem σ (share false) 2 ∅ (supp (data (.num 0))) w := by
    have id : (σ.withTbl locked).setThr 2 (setOne (releaseN 0 c)) (holding (.num 0)) = w := one_setThr table ..
    rw [← id]
    exact .acquire e (acquire _ (FMap.val_insert_self _ _ _))
  obtain ⟨V, a, z, f⟩ := act (fit_stage _) start D
  have wth : w.pool.val 2 = some (setOne (releaseN 0 c), holding (.num 0)) := FMap.val_single_self _ _
  obtain ⟨g, parts, j⟩ := f.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some wth))
  rw [Cfg.part_thr_of wth] at j
  obtain ⟨member, frame⟩ := store_frame j.1
  have store := Step.base (sem := (thr ℕ).sem) wth parts j (write_step member) frame
  have id : w.setThr 2 (releaseN 0 c) (holding (.num 1)) = r := one_setThr locked ..
  change Step _ _ _ _ _ _ _ (w.setThr 2 (releaseN 0 c) (holding (.num 1))) at store
  rw [id] at store
  obtain ⟨K, b, fit⟩ := act ⟨_, f⟩ store V
  have rel : Step (model ℕ).Mt (thr ℕ).sem r (share false) 2 ∅ ∅ (one signal c (share false)) := by
    have th : r.pool.val 2 = some (releaseN 0 c, holding (.num 1)) := FMap.val_single_self _ _
    have tbl : r.toTbl.lkIns 0 (predicate, .free (data (.num 1))) = signal := by
      change locked.lkIns _ _ = _
      rw [locked, Tbl.lkIns_lkIns, table, Tbl.lkIns_lkIns]
    have update : (r.withTbl signal).setThr 2 c (share false) = one signal c (share false) := one_setThr locked ..
    rw [← update, ← tbl]
    exact .release th (release _ (FMap.val_insert_self _ _ _))
  obtain ⟨U, d, good⟩ := act fit rel K
  exact ⟨U, ((Relation.ReflTransGen.single a).tail b).tail d, good⟩

end Proofs
end
end SSA.Designated.SC.Std.LockBudget
