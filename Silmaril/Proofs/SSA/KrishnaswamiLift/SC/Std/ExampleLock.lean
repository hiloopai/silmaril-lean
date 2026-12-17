module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.Eff.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open _root_.SSA.Std (SBase SEOpD16 eff2c9BA eff29BA numTD16)
open _root_.SSA.V60339516.Ref (CDerOn)
open _root_.SSA.Std (half_pos' half_le_one)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : CAx (thr 𝔸)}

local macro "ok" : term => `(by decide)

namespace Proofs

theorem child2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) eff2c9BA) := by
  lg_simp
  unfold child2 eff2c9BA
  -- acquire: the level `0` of the lock is below the level `1` of the thread
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [halfF_assn, star_emp]))
  -- write
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.write) _ .unit
    (F := ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
      (heldA (1 / 2) half_pos' half_le_one (.var .z) lockR.wk)).star Assn.emp) ?_)
    (entails_of_eq (by
      lg_simp; rw [lockR_assn₁, write_preAt]
      exact star_acq _ _ _ _))
  -- release: `x ↦ 1` entails `x ↦ −`
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := lockR.wk.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numTD16 1)))
      (((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
        (heldA (1 / 2) half_pos' half_le_one (.var (.s .z)) lockR.wk.wk)).star Assn.emp)
      (liftA_mono (pt_entails_ptAny _ _))
      (by lg_simp; rw [write_postAt, pt_wk_num, wk_star, wk_star, obsA_wk, cellA_wk, wk_emp])
      (by
        rw [lockR_assn₂]
        exact (star_acq _ _ _ _).symm))
  -- the exit
  refine CDerOn.conseq ok μ (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn)
    (V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, assn_wk, halfF_assn, cellA_wk]
  lg_simp

theorem rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) := by
  unfold rest2W
  -- read, at the value `v'`
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok (Sg := specs 𝔸) μ (f := SEOpD16.read)
    _ (.var .z)
    (F := ((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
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
      (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)).star
        (handle (.var (.s (.s .z))) halfF.wk.wk.wk))
      (liftA_mono (Entails.trans' (entails_of_eq (read_postAt _ _))
        (Entails.trans' (and_entails_right _ _)
          (Entails.trans' (entails_of_eq (pt_wk_var _ _)) (pt_entails_ptAny _ _)))))
      (by lg_simp; rw [wk_star, wk_star, obsA_wk, cellA_wk, handle_wk]; rfl)
      (by
        rw [lockR_assn₄]
        exact (star_acq _ _ _ _).symm))
  -- join: the level `1` of the child is below `⊤`, and the lockset is empty
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.joinObs (fun _ h => h.1.1) μ (Q := halfF.wk.wk.wk)
    (F := lockA (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)
    (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      show ((Designated.Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insert]
      exact star_right_comm _ _ _))
  -- destroy: the two halves of the lock
  refine CDerOn.conseq ok μ (CDerOn.destroy ok μ (R := lockR.wk.wk.wk.wk) (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)
    ?_)
    (entails_of_eq (by
      rw [assn_wk, assn_wk, assn_wk, halfF_assn, cellA_wk, cellA_wk, cellA_wk, lockA_half,
        star_assoc]
      exact star_comm _ _))
  -- free
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.free) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by lg_simp; rw [lockR_assn₄, free_preAt]; rfl))
  -- the exit
  refine CDerOn.conseq ok μ (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star Assn.emp)
    (V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, obsA_wk]
      exact star_comm _ _))

theorem prog2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) eff29BA) := by
  unfold prog2 eff29BA
  -- alloc
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.opL ok μ (f := SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  -- newlock: `x ↦ 0` entails `x ↦ −`
  refine CDerOn.conseq ok μ (CDerOn.newlock ok μ (R := lockR) (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)
    (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numTD16 0))) (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by lg_simp; rw [alloc_postAt_num, obsA_wk])
      (by rw [lockR_assn]))
  -- fork: the child takes a half of the lock
  refine CDerOn.conseq ok μ (V2cf150ea.Ref.CDerOn.forkObs (fun _ h => h.1.1) μ (P := halfF) (Q := halfF)
    (F := (lockA (1 / 2) half_pos' half_le_one (.var .z) lockR.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok μ (child2_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by rw [lockA_half, halfF_assn, obsA_wk, star_assoc]))
  -- acquire: the level `0` of the lock is below `⊤`
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := lockR.wk.wk) (F := handle (.var .z) halfF.wk)
    (m := ⊤) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [wk_star, cellA_wk, obsA_wk]
      exact star_rotate _ _ _))
  -- ∃: the value of the cell
  refine CDerOn.conseq ok μ (CDerOn.exReg ok μ (r := rest2)
    (P := (liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
      (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldA (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
        (handle (.var (.s .z)) halfF.wk.wk))) (rest2W_der μ))
    (entails_of_eq (by
      lg_simp; rw [lockR_assn₂, star_acq, ptAny_eq_ex, liftA_ex, ex_star, wk_star, wk_star, obsA_wk,
        cellA_wk, handle_wk]
      rfl))

end Proofs

end SSA.V2cf150ea.SC.Std
