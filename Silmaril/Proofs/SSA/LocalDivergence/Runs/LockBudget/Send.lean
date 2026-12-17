module

public import Silmaril.SSA.LocalDivergence.Runs.LockBudget.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.LockBudget.Flip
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

/-- Suspend the other threads while the actor sends. -/
structure Sender where
  pool : Config
  actor : ℕ

namespace Sender

abbrev place (s : Sender) (T : Tbl ℕ (Heap ℕ) (thr ℕ).Fml) (c : (thr ℕ).Tr Unit) (p : Owned) : Config :=
  (s.pool.withTbl T).setThr s.actor c p

abbrev ready (s : Sender) (x : Stage) := s.place table (run x) (share false)

abbrev Fitting (s : Sender) : Prop := Fits (thr ℕ).sem (s.ready (.count 0)) (share false)

def solo : Sender := ⟨initial, 2⟩

theorem solo_ready (x : Stage) : solo.ready x = atStage x := one_setThr table ..

theorem fitting_solo : Fitting solo := by
  unfold Fitting
  rw [solo_ready]
  exact fits

theorem ready_fits {s : Sender} (fit : s.Fitting) (x : Stage) :
    Fits (thr ℕ).sem (s.ready x) (share false) := by
  obtain ⟨w, h⟩ := fit
  have ht : (s.ready (.count 0)).pool.val s.actor = some (run (.count 0), share false) :=
    FMap.val_insert_self _ _ _
  have upd := (fitsAt_setThr_tree (c' := run x) ht).mpr h
  rw [ready, place, Cfg.setThr_setThr] at upd
  exact ⟨w, upd⟩

abbrev signal := (heldTbl (W := Heap ℕ) 0 predicate).lkIns 0 (predicate, .free (data (.num 1)))
abbrev locked := table.lkIns 0 (predicate, .held)

private theorem act {σ ρ : Config} {i N} (fit : Fits (thr ℕ).sem σ (share false))
    (h : Step (model ℕ).Mt (thr ℕ).sem σ (share false) i ∅ N ρ) (D : Finset ℕ) :
    ∃ V, system.step (D, σ, .wait) (V, ρ, .wait) ∧ Fits (thr ℕ).sem ρ (share false) := by
  obtain ⟨z, hz⟩ := fit
  exact ⟨_, .mk hz h (by simp), h.fits ⟨_, hz⟩⟩

variable {s : Sender}

theorem select (fit : s.Fitting) {u x y : Stage} (eq : run u = flip (run x) (run y))
    (D : Finset ℕ) (opt : Bool) :
    ∃ V, system.step (D, s.ready u, .wait) (V, s.ready (if opt then x else y), .wait) := by
  obtain ⟨_, f⟩ := ready_fits fit u
  have h : (s.ready u).pool.val s.actor = some (flip (run x) (run y), share false) := by
    rw [← eq]
    exact FMap.val_insert_self _ _ _
  have go := turn (E := observer) (D := D) (q := .wait) f h opt
  rw [ready, place, Cfg.setThr_setThr] at go
  cases opt <;> exact ⟨_, go⟩

theorem send_block (ok : s.Fitting) {u v : Stage} (e : run u = send (run v)) (D : Finset ℕ) :
    ∃ V, system.SReach (D, s.ready u, .wait) (V, s.place signal (run v) (share false), .wait) ∧
      Fits (thr ℕ).sem (s.place signal (run v) (share false)) (share false) := by
  let c := run v
  let σ := s.ready u
  let w := s.place locked (setOne (releaseN 0 c)) (holding (.num 0))
  let r := s.place locked (releaseN 0 c) (holding (.num 1))
  have e : σ.pool.val s.actor = some (send c, share false) := by
    rw [show send c = run u from e.symm]
    exact FMap.val_insert_self _ _ _
  have start : Step (model ℕ).Mt (thr ℕ).sem σ (share false) s.actor ∅ (supp (data (.num 0))) w := by
    have id : (σ.withTbl locked).setThr s.actor (setOne (releaseN 0 c)) (holding (.num 0)) = w :=
      Cfg.setThr_setThr (s.pool.withTbl locked) ..
    rw [← id]
    exact .acquire e (acquire _ (FMap.val_insert_self _ _ _))
  obtain ⟨V, a, z, f⟩ := act (ready_fits ok _) start D
  have wth : w.pool.val s.actor = some (setOne (releaseN 0 c), holding (.num 0)) := FMap.val_insert_self _ _ _
  obtain ⟨g, parts, j⟩ := f.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some wth))
  rw [Cfg.part_thr_of wth] at j
  obtain ⟨member, frame⟩ := store_frame j.1
  have store := Step.base (sem := (thr ℕ).sem) wth parts j (write_step member) frame
  have id : w.setThr s.actor (releaseN 0 c) (holding (.num 1)) = r := Cfg.setThr_setThr (s.pool.withTbl locked) ..
  change Step _ _ _ _ _ _ _ (w.setThr s.actor (releaseN 0 c) (holding (.num 1))) at store
  rw [id] at store
  obtain ⟨K, b, fit⟩ := act ⟨_, f⟩ store V
  have rel : Step (model ℕ).Mt (thr ℕ).sem r (share false) s.actor ∅ ∅ (s.place signal c (share false)) := by
    have th : r.pool.val s.actor = some (releaseN 0 c, holding (.num 1)) := FMap.val_insert_self _ _ _
    have tbl : r.toTbl.lkIns 0 (predicate, .free (data (.num 1))) = signal := by
      change locked.lkIns _ _ = _
      rw [locked, Tbl.lkIns_lkIns, table, Tbl.lkIns_lkIns]
    have update : (r.withTbl signal).setThr s.actor c (share false) = s.place signal c (share false) :=
      Cfg.setThr_setThr (s.pool.withTbl signal) ..
    rw [← update, ← tbl]
    exact .release th (release _ (FMap.val_insert_self _ _ _))
  obtain ⟨U, d, good⟩ := act fit rel K
  exact ⟨U, ((Relation.ReflTransGen.single a).tail b).tail d, good⟩

end Sender
end Proofs
end
end SSA.Designated.SC.Std.LockBudget
