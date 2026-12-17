module

public import Silmaril.SSA.AcquireChoice.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawReleaseR.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDTotLaws.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Thms

/-!
# Total witnesses after delivery and partial safety before delivery

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. Independent Silmaril proof.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

@[expose] public section

namespace SSA.Pool.AcquireChoice.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

section Premise

variable {k i : ℕ} {D : Finset ℕ} {tot : Prop}

abbrev safe (tot : Prop) (k i : ℕ) := machine.SafeDTotRev tot sem lvl (post k i) (fun _ _ => ∅)

abbrev below (k i : ℕ) := SC.Pool.TotBelow machine sem lvl (post k i)

theorem outer_below : Below 1 2 ∅ := ⟨by simp, by simp⟩

theorem supports_ret : Supports (↑D : Set ℕ) (Tree.ret () : Code) := by
  intro π _; rw [Tree.smul_ret]

theorem supports_finish (hk : k ∈ D) : Supports (↑D : Set ℕ) (finish k) :=
  supports_releaseN hk supports_ret

theorem supports_rest (hk : k ∈ D) (hi' : i ∈ D) : Supports (↑D : Set ℕ) (rest k i) :=
  supports_acquireN hi' (supports_releaseN hi' (supports_finish hk))

theorem finish_safe (ne : k ≠ i) (hk : k ∈ D) (b : Bool) {O : Finset ℕ} (hO : O ⊆ {1}) :
    safe tot k i D (finish k) (held k i b) 2 O := by
  have mem : parcel i b ∈ sem (gate i) := ⟨b, rfl⟩
  refine Machine.safeDTot_releaseRev (supports_finish hk) (cl := outer i true) rfl (precise _)
    (join_cell_cell2 ne _ _) mem (join_emp _) (fun _ => noHeld _ _ mem) ?_
  intro u ju
  obtain rfl := join_func ju (join_comm (join_emp _))
  refine Machine.safeDTot_retRev supports_ret ⟨?_, rfl⟩
  change O.erase 1 = ∅
  exact Finset.subset_empty.mp (by simpa using Finset.erase_subset_erase 1 hO)

theorem rest_safe (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) (b : Bool) (ht : tot → b = false) :
    safe tot k i D (rest k i) (held k i b) 2 {1} := by
  have hh : (inner b).held = false := by cases b <;> rfl
  have he : sem (inner b).fml = {emp} := by cases b <;> rfl
  have hb : tot → Below (lvl (inner b).fml) 2 {1} := by
    intro h
    rw [ht h]
    change Below 0 2 {1}
    exact ⟨by simp, by simp⟩
  refine Machine.safeDTot_acquireRev (supports_rest hk hi') hh (join_comm (join_cell_cell2 ne _ _)) hb ?_
  intro r mem a u ja ju
  rw [he] at mem
  obtain rfl : r = emp := mem
  obtain rfl := join_func ju (join_emp _)
  rw [NomSepAlg.supp_emp, Finset.union_empty]
  refine Machine.safeDTot_releaseRev (supports_releaseN hi' (supports_finish hk))
    (cl := (inner b).setHeld true) rfl (precise _) ja
    (show emp ∈ sem (inner b).fml by rw [he]; rfl) (join_comm (join_emp _))
    (fun _ => noHeld_emp) ?_
  intro v jv
  have eq : ((inner b).setHeld true).setHeld false = inner b := by cases b <;> rfl
  rw [eq] at jv
  obtain rfl := join_func jv (join_comm (join_cell_cell2 ne _ _))
  apply finish_safe ne hk b
  change (insert (lvl (inner b).fml) ({1} : Finset ℕ)).erase (lvl (inner b).fml) ⊆ {1}
  simp only [Finset.erase_insert_eq_erase]; exact Finset.erase_subset ..

theorem univSafe {c : Code} {p : Resource} {m O} (h : safe tot k i D c p m O) :
    machine.SafeDRev sem (fun _ => Set.univ) (fun _ => ∅) D c p := by
  exact h.safeD.conseq (fun _ => Set.subset_univ _) (fun _ _ h => h.choose_spec)

theorem high_equiv (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    EquivRet machine sem D (rest k i) (finish k) (held k i true) := by
  have total := finish_safe (tot := True) ne hk true (O := {1}) subset_rfl
  have lower := rest_safe (tot := False) ne hk hi' true False.elim
  exact EquivR.acquire_release Heap.w1 Designated.SC.Std.mt_equivariant equivariant
    (fun _ _ _ => subset_rfl) (join_comm (join_cell_cell2 ne (outer i true) (LCell.full false hi)))
    (univSafe lower) (univSafe total)

theorem rest_below (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) (b : Bool) :
    below k i D (rest k i) (held k i b) 2 {1} := by
  cases b
  · exact SC.Pool.TotBelow.of_safeDTot (fun _ _ _ _ => subset_rfl)
      (rest_safe ne hk hi' false (fun _ => rfl))
  exact ⟨D, finish k, subset_rfl, (high_equiv ne hk hi').1,
    finish_safe ne hk true subset_rfl⟩

theorem premise (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    machine.SafeDTFRev True sem lvl
      (fun Q _ => SC.Pool.TotBelow machine sem lvl Q) (post k i) (fun _ _ => ∅)
      D (subject k i) (start k i) 2 ∅ := by
  refine Machine.safeDTF_acquireRev (supports_acquireN hk (supports_rest hk hi'))
    (cl := outer i false) rfl (join_comm (join_emp _))
    (fun _ => outer_below) ?_
  rintro r ⟨b, rfl⟩ a u ja ju
  obtain rfl := join_func ja (join_comm (join_emp _))
  obtain rfl := join_func ju (join_comm (join_cell_cell2 ne _ _))
  exact rest_below ne (Finset.mem_union_left _ hk) (Finset.mem_union_left _ hi') b

theorem subject_partial (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    safe False k i D (subject k i) (start k i) 2 ∅ := by
  refine Machine.safeDTot_acquireRev (supports_acquireN hk (supports_rest hk hi'))
    (cl := outer i false) rfl (join_comm (join_emp _)) False.elim ?_
  rintro r ⟨b, rfl⟩ a u ja ju
  obtain rfl := join_func ja (join_comm (join_emp _))
  obtain rfl := join_func ju (join_comm (join_cell_cell2 ne _ _))
  exact rest_safe ne (Finset.mem_union_left _ hk) (Finset.mem_union_left _ hi') b False.elim

end Premise

end
end SSA.Pool.AcquireChoice.Proofs
