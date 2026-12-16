module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_child2_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) eff2c9BA) := by
  lg_simp
  unfold child2 eff2c9BA
  -- acquire: the level `0` of the lock is below the level `1` of the thread
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [halfF_assn, Ref.star_emp]))
  -- write
  refine CDerOn.conseq ok μ (CDerOn.op ok μ (f := SEOpD16.write) _ .unit
    (F := ((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
      (heldA (1 / 2) half_pos' half_le_one (.var .z) lockR.wk)).star Assn.emp) ?_)
    (entails_of_eq (by
      lg_simp; rw [lockR_assn₁, write_preAt]
      exact Ref.star_acq _ _ _ _))
  -- release: `x ↦ 1` entails `x ↦ −`
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := lockR.wk.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numTD16 1)))
      (((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
        (heldA (1 / 2) half_pos' half_le_one (.var (.s .z)) lockR.wk.wk)).star Assn.emp)
      (liftA_mono (pt_entails_ptAny _ _))
      (by lg_simp; rw [write_postAt, pt_wk_num, Ref.wk_star, Ref.wk_star, Ref.obsA_wk, Ref.cellA_wk, Ref.wk_emp])
      (by
        rw [lockR_assn₂]
        exact (Ref.star_acq _ _ _ _).symm))
  -- the exit
  refine CDerOn.conseq ok μ (P := (Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn)
    (CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq ?_)
  show ((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [Ref.obsA_erase_insert, Ref.star_emp, Ref.assn_wk, halfF_assn, Ref.cellA_wk]
  lg_simp

theorem proof_rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) := by
  unfold rest2W
  -- read, at the value `v'`
  refine CDerOn.conseq ok μ (CDerOn.op ok (Sg := specs 𝔸) μ (f := SEOpD16.read)
    _ (.var .z)
    (F := ((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
      (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
      (handle (.var (.s .z)) halfF.wk.wk)) ?_)
    (entails_of_eq rfl)
  -- release: `v = v' ∧ x ↦ v'` entails `x ↦ −`
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := lockR.wk.wk.wk.wk)
    (F := handle (.var (.s (.s .z))) halfF.wk.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame
      (liftA _ (((specs 𝔸).sp SEOpD16.read).postAt (.var (.s (.s (.s .z)))) (.var .z)))
      (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)).star
        (handle (.var (.s (.s .z))) halfF.wk.wk.wk))
      (liftA_mono (Entails.trans' (entails_of_eq (read_postAt _ _))
        (Entails.trans' (and_entails_right _ _)
          (Entails.trans' (entails_of_eq (pt_wk_var _ _)) (pt_entails_ptAny _ _)))))
      (by lg_simp; rw [Ref.wk_star, Ref.wk_star, Ref.obsA_wk, Ref.cellA_wk, Ref.handle_wk]; rfl)
      (by
        rw [lockR_assn₄]
        exact (Ref.star_acq _ _ _ _).symm))
  -- join: the level `1` of the child is below `⊤`, and the lockset is empty
  refine CDerOn.conseq ok μ (CDerOn.joinObs (fun _ h => h.1) μ (Q := halfF.wk.wk.wk)
    (F := lockA (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)
    (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      show ((Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [Ref.obsA_erase_insert]
      exact star_right_comm _ _ _))
  -- destroy: the two halves of the lock
  refine CDerOn.conseq ok μ (CDerOn.destroy ok μ (R := lockR.wk.wk.wk.wk) (F := Ref.obsA (thr 𝔸) _ ⊤ ∅)
    ?_)
    (entails_of_eq (by
      rw [Ref.assn_wk, Ref.assn_wk, Ref.assn_wk, halfF_assn, Ref.cellA_wk, Ref.cellA_wk, Ref.cellA_wk, Ref.lockA_half,
        Ref.star_assoc]
      exact star_comm _ _))
  -- free
  refine CDerOn.conseq ok μ (CDerOn.op ok μ (f := SEOpD16.free) _ .unit
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by lg_simp; rw [lockR_assn₄, free_preAt]; rfl))
  -- the exit
  refine CDerOn.conseq ok μ (P := (Ref.obsA (thr 𝔸) _ ⊤ ∅).star Assn.emp)
    (CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [free_postAt, Ref.liftA_emp, Ref.obsA_wk]
      exact star_comm _ _))

theorem proof_prog2_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Ref.obsA (thr 𝔸) [] ⊤ ∅) eff29BA) := by
  unfold prog2 eff29BA
  -- alloc
  refine CDerOn.conseq ok μ (CDerOn.op ok μ (f := SEOpD16.alloc) _ .unit
    (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, Ref.liftA_emp, Ref.emp_star]))
  -- newlock: `x ↦ 0` entails `x ↦ −`
  refine CDerOn.conseq ok μ (CDerOn.newlock ok μ (R := lockR) (F := Ref.obsA (thr 𝔸) _ ⊤ ∅)
    (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numTD16 0))) (Ref.obsA (thr 𝔸) _ ⊤ ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by lg_simp; rw [alloc_postAt_num, Ref.obsA_wk])
      (by rw [lockR_assn]))
  -- fork: the child takes a half of the lock
  refine CDerOn.conseq ok μ (CDerOn.forkObs (fun _ h => h.1) μ (P := halfF) (Q := halfF)
    (F := (lockA (1 / 2) half_pos' half_le_one (.var .z) lockR.wk).star
      (Ref.obsA (thr 𝔸) _ ⊤ ∅))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok μ (proof_child2_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by rw [Ref.lockA_half, halfF_assn, Ref.obsA_wk, Ref.star_assoc]))
  -- acquire: the level `0` of the lock is below `⊤`
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := lockR.wk.wk) (F := handle (.var .z) halfF.wk)
    (m := ⊤) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [Ref.wk_star, Ref.cellA_wk, Ref.obsA_wk]
      exact star_rotate _ _ _))
  -- ∃: the value of the cell
  refine CDerOn.conseq ok μ (CDerOn.exReg ok μ (r := rest2)
    (P := (liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
      (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
        (handle (.var (.s .z)) halfF.wk.wk))) (proof_rest2W_der μ))
    (entails_of_eq (by
      lg_simp; rw [lockR_assn₂, Ref.star_acq, ptAny_eq_ex, Ref.liftA_ex, Ref.ex_star, Ref.wk_star, Ref.wk_star, Ref.obsA_wk,
        Ref.cellA_wk, Ref.handle_wk]
      rfl))

theorem proof_prog2_run :
    (model 𝔸).M.withSched.Triple (run2 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2)
        (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (proof_prog2_der (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog2_total :
    (model 𝔸).M.withSched.TripleTotal (run2 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post2)) :=
  CDerOn.run_tripleTotal_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (proof_prog2_der (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

end

end SC.Std

end SSA.Designated
