module

public import Silmaril.SSA.Krishnaswami.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Std.Fml.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Closed.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_halfF_assnRev : (halfF (𝔸 := 𝔸)).assn =
    lockARev (1 / 2) half_pos' half_le_one (.var .z) lockR.wk :=
  fml_lock_assnRev _ _ _ _ _ _ _

theorem proof_child2_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) eff2c) := by
  unfold child2 eff2c
  -- acquire: the level `0` of the lock is below the level `1` of the thread
  refine CDerOnRev.conseq ok μ (CDerOnRev.acquire ok μ (R := lockR.wk) (F := Assn.emp) (v := .var .z)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by rw [proof_halfF_assnRev, star_emp]))
  -- write
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.write) (.pair (.var (.s .z)) (numT 1)) .unit
    (F := ((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
      (heldARev (1 / 2) half_pos' half_le_one (.var .z) lockR.wk)).star Assn.emp) ?_)
    (entails_of_eq (by
      rw [lockR_assn₁, write_preAt]
      exact star_acq _ _ _ _))
  -- release: `x ↦ 1` entails `x ↦ −`
  refine CDerOnRev.conseq ok μ (CDerOnRev.release ok μ (R := lockR.wk.wk) (F := Assn.emp) (v := .var (.s .z))
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numT 1)))
      (((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
        (heldARev (1 / 2) half_pos' half_le_one (.var (.s .z)) lockR.wk.wk)).star Assn.emp)
      (liftA_mono (pt_entails_ptAny _ _))
      (by rw [write_postAt, pt_wk_num, wk_star, wk_star, obsA_wk, cellA_wkRev, wk_emp])
      (by
        rw [lockR_assn₂]
        exact (star_acq _ _ _ _).symm))
  -- the exit
  refine CDerOnRev.conseq ok μ (P := (Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn)
    (CDerOnRev.exit (fun _ h => h.1) μ .unit (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq ?_)
  show ((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, assn_wk, proof_halfF_assnRev, cellA_wkRev]

theorem proof_rest2W_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldARev (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) := by
  unfold rest2W
  -- read, at the value `v'`
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok (Sg := specs 𝔸) μ (f := SEOp.read)
    (.var (.s (.s (.s .z)))) (.var .z)
    (F := ((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
      (heldARev (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
      (handle (.var (.s .z)) halfF.wk.wk)) ?_)
    (entails_of_eq rfl)
  -- release: `v = v' ∧ x ↦ v'` entails `x ↦ −`
  refine CDerOnRev.conseq ok μ (CDerOnRev.release ok μ (R := lockR.wk.wk.wk.wk)
    (F := handle (.var (.s (.s .z))) halfF.wk.wk.wk) (v := .var (.s (.s (.s .z))))
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame
      (liftA _ (((specs 𝔸).sp SEOp.read).postAt (.var (.s (.s (.s .z)))) (.var .z)))
      (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldARev (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)).star
        (handle (.var (.s (.s .z))) halfF.wk.wk.wk))
      (liftA_mono (Entails.trans' (entails_of_eq (read_postAt _ _))
        (Entails.trans' (and_entails_right _ _)
          (Entails.trans' (entails_of_eq (pt_wk_var _ _)) (pt_entails_ptAny _ _)))))
      (by rw [wk_star, wk_star, obsA_wk, cellA_wkRev, handle_wk])
      (by
        rw [lockR_assn₄]
        exact (star_acq _ _ _ _).symm))
  -- join: the level `1` of the child is below `⊤`, and the lockset is empty
  refine CDerOnRev.conseq ok μ (CDerOnRev.joinObs (fun _ h => h.1) μ (Q := halfF.wk.wk.wk)
    (F := lockARev (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)
    (v := .var (.s (.s .z))) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      show ((Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insert]
      exact star_right_comm _ _ _))
  -- destroy: the two halves of the lock
  refine CDerOnRev.conseq ok μ (CDerOnRev.destroy ok μ (R := lockR.wk.wk.wk.wk) (F := Ref.obsA (thr 𝔸) _ ⊤ ∅)
    (v := .var (.s (.s (.s .z)))) ?_)
    (entails_of_eq (by
      rw [assn_wk, assn_wk, assn_wk, proof_halfF_assnRev, cellA_wkRev, cellA_wkRev, cellA_wkRev, lockA_halfRev,
        star_assoc]
      exact star_comm _ _))
  -- free
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.free) (.var (.s (.s (.s (.s .z))))) .unit
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by rw [lockR_assn₄, free_preAt]))
  -- the exit
  refine CDerOnRev.conseq ok μ (P := (Ref.obsA (thr 𝔸) _ ⊤ ∅).star Assn.emp)
    (CDerOnRev.exit (fun _ h => h.1) μ (.var (.s .z)) (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, obsA_wk]
      exact star_comm _ _))

theorem proof_prog2_derRev (μ : Mode) :
    CDerOnRev (specs 𝔸) (effRev 𝔸) Ax CRuleRev.NoEqEffect (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Ref.obsA (thr 𝔸) [] ⊤ ∅) eff2) := by
  unfold prog2 eff2
  -- alloc
  refine CDerOnRev.conseq ok μ (CDerOnRev.op ok μ (f := SEOp.alloc) (numT 0) .unit
    (F := Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  -- newlock: `x ↦ 0` entails `x ↦ −`
  refine CDerOnRev.conseq ok μ (CDerOnRev.newlock ok μ (R := lockR) (F := Ref.obsA (thr 𝔸) _ ⊤ ∅)
    (fun _ => thr_precise _) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numT 0))) (Ref.obsA (thr 𝔸) _ ⊤ ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by rw [alloc_postAt_num, obsA_wk])
      (by rw [lockR_assn]))
  -- fork: the child takes a half of the lock
  refine CDerOnRev.conseq ok μ (CDerOnRev.forkObs (fun _ h => h.1) μ (P := halfF) (Q := halfF)
    (F := (lockARev (1 / 2) half_pos' half_le_one (.var .z) lockR.wk).star
      (Ref.obsA (thr 𝔸) _ ⊤ ∅))
    (fun _ => thr_precise _) (fun _ => thr_noHeld _) (proof_child2_derRev μ) ?_)
    (entails_of_eq (by rw [lockA_halfRev, proof_halfF_assnRev, obsA_wk, star_assoc]))
  -- acquire: the level `0` of the lock is below `⊤`
  refine CDerOnRev.conseq ok μ (CDerOnRev.acquire ok μ (R := lockR.wk.wk) (F := handle (.var .z) halfF.wk)
    (v := .var (.s .z)) (m := ⊤) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [wk_star, cellA_wkRev, obsA_wk]
      exact star_rotate _ _ _))
  -- ∃: the value of the cell
  refine CDerOnRev.conseq ok μ (CDerOnRev.exReg ok μ (r := rest2)
    (P := (liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
      (((Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldARev (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
        (handle (.var (.s .z)) halfF.wk.wk))) (proof_rest2W_derRev μ))
    (entails_of_eq (by
      rw [lockR_assn₂, star_acq, ptAny_eq_ex, liftA_ex, ex_star, wk_star, wk_star, obsA_wk,
        cellA_wkRev, handle_wk]
      rfl))

end

end Std

end SSA
