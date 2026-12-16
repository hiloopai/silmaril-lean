module

public import Silmaril.Proofs.SSA.RAVPool.Publication
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-! A raw lock publication distinguishes two publicly equivalent trees. -/

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

private theorem lock_fits (t l : A) (c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit) :
    Fits (fun _ : Unit => {emp})
      (Cfg.one ((⟨FMap.empty, FMap.empty⟩ : Tbl A (Heap A) Unit).lkIns l ((), .free emp))
        t c (SSA.cell (Heap A) l (LCell.full false ())) none) emp := by
  let s := Cfg.closed t c (emp : Part A (Heap A) Unit)
  let sem : Unit → Set (Part A (Heap A) Unit) := fun _ => {emp}
  have hf : FitsAt sem s emp emp := fitsAt_closed (join_emp emp)
  have ht : s.pool.val t = some (c, emp) := FMap.val_single_self _ _
  have act := TAct.newlock (sem := sem) (T := s.toTbl) l () emp
    (fun _ _ _ h h' _ _ => h.trans h'.symm) rfl rfl (join_emp emp) (join_comm (join_emp _))
  have h := act.fitsAt_thr trivial hf ht c
  unfold s Cfg.closed at h
  rw [one_setThr] at h
  exact h

theorem strict (t l a : A) :
    let H := over A
    let sem : Unit → Set (Part A (Heap A) Unit) := fun _ => {emp}
    let E := Pool.Env.still Unit (emp : Part A (Heap A) Unit)
    let V := RA.View.zero.set a 1
    let p := SSA.cell (RAV.Mem A) l (LCell.full false ())
    let c : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit := Tree.ret ()
    let d := acquireN l (releaseN l c)
    ∃ (D : Finset A) (T : Tbl A (Heap A) Unit) (r : Store A (RAV.Mem A)),
      let x := ((D, Cfg.one T t d (H.eraseP p) none, PUnit.unit), r)
      let y := ((D, Cfg.one T t c (H.eraseP p) none, PUnit.unit), r)
      Related H sem (fun _ => ∅) D V d c p ∧ Calibrated H sem E x ∧ Calibrated H sem E y ∧
      r (.thr t) = (p.1, V) ∧ T.lk.val l = some ((), .free emp) ∧ (r (.lock l)).2 = RA.View.zero ∧
      ∃ z, (system H sem E).Reach x z ∧ z.1.2.1.pool.dom = ∅ ∧
        shows H sem E y (.ends z.1.2.1 PUnit.unit) ∧ (z.2 (.lock l)).2.ts a = 1 ∧
        ∀ u, (system H sem E).Reach y u → (u.2 (.lock l)).2.ts a = 0 := by
  intro H sem E V p c d
  let D : Finset A := {t, l, a}
  let T₀ : Tbl A (Heap A) Unit := ⟨FMap.empty, FMap.empty⟩
  let T := T₀.lkIns l ((), .free emp)
  let s := Cfg.one T t d (H.eraseP p) none
  have ht : s.pool.val t = some (d, H.eraseP p) := FMap.val_single_self _ _
  have hl : T.lk.val l = some ((), .free emp) := FMap.val_insert_self _ _ _
  have ep : H.eraseP p = SSA.cell (Heap A) l (LCell.full false ()) := H.eraseP_cell _ _
  have hj : Join emp (SSA.cell (Heap A) l (LCell.full false ())) (H.eraseP p) := by
    rw [ep]; exact join_comm (join_emp _)
  have hf : Fits sem s (E.part PUnit.unit) := by
    unfold s; rw [ep]; exact lock_fits t l d
  have he (π : FinPerm A) (Q : Unit) (w : Part A (Heap A) Unit) (h : w ∈ sem Q) :
      π • w ∈ sem (π • Q) := by
    change π • w = emp
    rw [show w = emp from h, NomSepAlg.smul_emp]
  have hx : Supports (↑D : Set A) c := fun π _ => Tree.smul_ret π _
  have hs : SafeRetRev (Std.machD16 A) sem D d (H.eraseP p) :=
    safeD_acquire_release_ret (fun _ _ _ h h' _ _ => h.trans h'.symm) hj (by simp [D]) hx
  have hs' : SafeRetRev (Std.machD16 A) sem D c (H.eraseP p) :=
    Machine.safeD_retRev hx (Set.mem_univ _)
  have hv : supp (𝔸 := A) V ⊆ D := (RA.View.supp_set_subset _ a 1).trans (by simp [D, RA.View.supp_zero])
  have hm : supp (𝔸 := A) p.1 ⊆ D := by change supp (emp : RAV.Mem A) ⊆ _; simp [SSA.supp_emp]
  have hc : H.Cur V p.1 := H.cur_emp _
  have safe (k : Tree (thrSigF A Unit (Std.asigD16 A)).R Unit) :=
    H.rSafeD_iff_const (sem := sem) (Q₀ := Set.univ) (S₀ := ∅) (c := k) hc hv hm
  have hrel := wholeRelease (fun _ _ _ => Set.Subset.rfl) hc hv hm he (join_comm (join_emp p))
    ((safe _).mpr hs) ((safe _).mpr hs')
  have hunit : Supports (↑D : Set A) () := fun _ _ => rfl
  have h0 : supp (𝔸 := A) (emp : Part A (Heap A) Unit) ⊆ D := by simp [SSA.supp_emp]
  have hk : Start E D T t (H.eraseP p) none PUnit.unit := by
    have hp : supp (𝔸 := A) (H.eraseP p) ⊆ D := by
      rw [ep, SSA.supp_cell]
      exact Finset.insert_subset (by simp [D]) (supports_iff_supp.mp hunit)
    have h := start_still (X := Unit) (t₀ := t) h0 (by simp [D]) hp
    have hb : Supports (↑D : Set A) T := Tbl.supports_lkIns h.tbl (a := l) (by simp [D])
      (supports_pair hunit (LockE.supports_free h0))
    exact { h with tbl := hb }
  have hcur : Current H D (footprint s (E.part PUnit.unit) (.thr t)) (p.1, V) :=
    ⟨by rw [footprint, Cfg.part_thr_of ht]; rfl, hc, hm, hv⟩
  obtain ⟨r₀, h₀, hthr⟩ := extend (hk.known hs.unfold.sup) hcur
  let r := Function.update r₀ (.lock l) (emp, RA.View.zero)
  have hlock : (r (.lock l)).2 = RA.View.zero := by simp [r]
  have hr : r (.thr t) = (p.1, V) := by simp [r, hthr]
  have valid : Valid H E ((D, s, PUnit.unit), r) := by
    have hcur' : Current H D (footprint s (E.part PUnit.unit) (.lock l)) (emp, RA.View.zero) :=
      ⟨by rw [footprint, Cfg.part_lock_of (σ := s) hl]; exact H.erase_emp,
        H.cur_emp _, hm, by simp [RA.View.supp_zero]⟩
    have h := put h₀ (.lock l) hcur'
    rwa [Function.update_eq_self] at h
  have cx := calibratedOne hs Finset.Subset.rfl hk (stopOk_empty _) hf valid
  have cy := calibratedOne hs' Finset.Subset.rfl hk (stopOk_empty _) hf valid
  obtain ⟨K, r', hrun, hpub, _⟩ := publish hf valid ht (cl := LCell.full false ()) rfl hj hl
  have hend : ((s.dropThr t).putOut t () (H.eraseP p)).pool.dom = ∅ := by
    simp [Cfg.putOut, Cfg.dropThr, s, Cfg.one]
  refine ⟨D, T, r, hrel, cx, cy, hr, hl, hlock, _, hrun.reach, hend, ?_, ?_, ?_⟩
  · exact hrel.1.compare E _ _ _ _ _ r Finset.Subset.rfl hk (stopOk_empty _) hf valid hr
      (.ends _ PUnit.unit) ⟨hend, K, r', hrun.reach⟩
  · change (r' (.lock l)).2.ts a = 1
    rw [hpub, hr, hlock]
    simp [V]
  · intro u hu
    rw [return_lock hu, hlock]; rfl

end SSA.RAV.OpenPool.Proofs
