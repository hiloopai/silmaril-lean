module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Detached.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Spin
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Phase

/-!
# An execution with one parent turn, one child turn and one fresh mark per block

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

theorem meter_named : meter.Named ∅ where
  part π _ _ := (NomSepAlg.smul_emp π).symm
  move π _ _ _ _ _ _ _ h := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨Finset.map_singleton _ _, rfl, rfl, rfl⟩
  known _ _ _ _ _ _ h := h.2.1.symm.subset
  made V _ _ _ _ _ q _ _ h := by
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨fun π fix => fix q (by simp), fun _ _ => rfl⟩
  fresh _ _ _ _ _ _ h := by rw [h.2.2.1]; exact Finset.empty_subset _

private abbrev own := hdl (Heap ℕ) 1 emptyPost
private abbrev detach : (thr ℕ).Tr Unit := Tree.node ⟨.inr .detach, (1 : ℕ)⟩ (fun _ => spin Unit)
private abbrev raised :=
  ((((initial.setThr 1 (spin Unit) emp).withTbl (initial.toTbl.thIns 1 (emptyPost, .running))).setThr
    0 detach own).setTok 1 emptyPost)
private abbrev both := (raised.withTbl (raised.toTbl.thDel 1)).setThr 0 (spin Unit) emp

private theorem setup : ∃ K, system.SReach ({0}, initial, 0) (K, both, 0) ∧ Fits (thr ℕ).sem both emp := by
  have blank : FitsAt (thr ℕ).sem initial emp emp := fitsAt_one (join_emp emp)
  have head : initial.pool.val 0 = some (launch (fun _ => spin Unit), emp) := by
    rw [initial, loop_spawn]
    exact FMap.val_single_self _ _
  have unique : ∀ u ∈ (thr ℕ).sem emptyPost, u = emp := fun _ h => _root_.SSA.Std.Body.mem_sem_emp.mp h
  have fork : Step (model ℕ).Mt (thr ℕ).sem initial emp 0 {1} {1} raised := by
    refine Step.fork head (fun _ p r h k _ _ => (unique p h).trans (unique r k).symm)
      (_root_.SSA.Std.Body.mem_sem_emp.mpr rfl) (join_emp emp) ?_ ?_
      (.fork _ _ (FMap.val_empty 1) (join_comm (join_emp _))) blank.prod ?_
    · simp [initial, Cfg.one]
    · exact Finset.notMem_empty _
    · exact Finset.notMem_empty _
  have first : system.step ({0}, initial, 0) ({0} ∪ {1} ∪ supp (emp : Heap ℕ), raised, 0) := by
    refine EStep.mk (part := meter.part) (q := 0) blank fork ?_
    have empty : supp (𝔸 := ℕ) (emp : Heap ℕ) = ∅ := Finset.subset_empty.mp
      (supp_subset fun π _ => NomSepAlg.smul_emp π)
    change Disjoint {1} ({0} ∪ supp (emp : Heap ℕ))
    rw [empty]; simp
  have release : Step (model ℕ).Mt (thr ℕ).sem raised emp 0 ∅ ∅ both := by
    have atParent : raised.pool.val 0 = some (detach, own) := FMap.val_insert_self _ _ _
    exact Step.detach atParent (.detach 1 emptyPost .running (join_comm (join_emp _))
      unique (FMap.val_insert_self _ _ _) rfl)
  obtain ⟨z, fit⟩ := fork.fits ⟨_, blank⟩
  exact ⟨_, (Relation.ReflTransGen.single first).tail (.mk fit release (by simp)), release.fits ⟨_, fit⟩⟩

variable {σ : Config}

private theorem turn {t} {p : Owned} (ht : σ.pool.val t = some (spin Unit, p))
    (fit : Fits (thr ℕ).sem σ emp) (D : Finset ℕ) : ∃ V, Turn σ t D V := by
  obtain ⟨z, f⟩ := fit
  obtain ⟨_, rest, all⟩ := f.prod.take (Cfg.thr_mem_slots.mpr (FMap.mem_dom_of_eq_some ht))
  rw [Cfg.part_thr_of ht] at all
  let s := (model ℕ).flipS
  have act : (model ℕ).Mt.ActStep s.ch z.1 ∅ s.l z.1 :=
    ⟨_, s.step_eq _, Or.inl rfl, Finset.empty_subset _, by simp⟩
  have node := ht
  rw [spin_eq Unit] at node
  have st := Step.base (sem := (thr ℕ).sem) node rest all act all.1
  change Step _ _ _ _ _ _ _ (σ.setThr t (spin Unit) p) at st
  rw [Cfg.setThr_self ht] at st
  exact ⟨_, z, _, f, st, rfl⟩

theorem turn_step {t D V} (h : Turn σ t D V) (q : ℕ) : system.step (D, σ, q) (V, σ, q) := by
  obtain ⟨_, _, fit, st, rfl⟩ := h
  exact .mk fit st (by simp)

theorem block (fit : Fits (thr ℕ).sem σ emp) (a : σ.pool.val 0 = some (spin Unit, emp))
    (b : σ.pool.val 1 = some (spin Unit, emp)) (D : Finset ℕ) (q : ℕ) :
    ∃ V U K j, Turn σ 0 D V ∧ Turn σ 1 V U ∧ system.move (U, σ, q) true (K, σ, j) ∧
      j ∉ U ∧ j ∈ K := by
  obtain ⟨V, first⟩ := turn a fit D
  obtain ⟨U, second⟩ := turn b fit V
  obtain ⟨p, hp⟩ := fit
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (U ∪ supp p.1)
  refine ⟨V, U, U ∪ {j} ∪ supp p.1, j, first, second, ?_, fun mem => hj (Finset.mem_union_left _ mem), by simp⟩
  exact .mk hp ⟨rfl, rfl, rfl, rfl⟩ (.quiet rfl) ⟨_, hp⟩ (Finset.disjoint_singleton_left.mpr hj)

private theorem rounds (fit : Fits (thr ℕ).sem σ emp) (a : σ.pool.val 0 = some (spin Unit, emp))
    (b : σ.pool.val 1 = some (spin Unit, emp)) (K : Finset ℕ) (z : ℕ) :
    Infs (model ℕ).Mt (thr ℕ).sem meter K σ z := by
  refine ⟨fun u => u.2.1 = σ, rfl, ?_⟩
  rintro ⟨D, _, q⟩ rfl
  obtain ⟨_, _, _, _, first, second, mark, _⟩ := block fit a b D q
  exact ⟨_, _, (Sys.Reach.step (turn_step first q)).trans (.step (turn_step second q)), mark, rfl⟩

theorem witness : ∃ K σ, system.SReach ({0}, initial, 0) (K, σ, 0) ∧
    Fits (thr ℕ).sem σ emp ∧ σ.pool.val 0 = some (spin Unit, emp) ∧
    σ.pool.val 1 = some (spin Unit, emp) ∧ σ.tok.val 1 = some emptyPost ∧ σ.th.val 1 = none ∧
    system.Inf (K, σ, 0) := by
  obtain ⟨K, r, fit⟩ := setup
  have a : both.pool.val 0 = some (spin Unit, emp) := FMap.val_insert_self _ _ _
  have b : both.pool.val 1 = some (spin Unit, emp) := by
    change (((initial.pool.insert 1 _).insert 0 _).insert 0 _).val 1 = _
    rw [FMap.val_insert_of_ne _ (by decide), FMap.val_insert_of_ne _ (by decide), FMap.val_insert_self]
  exact ⟨K, both, r, fit, a, b, FMap.val_insert_self _ _ _, FMap.val_erase_self _ _, rounds fit a b K 0⟩

end Proofs
end
end SSA.Designated.SC.Std.Detached
