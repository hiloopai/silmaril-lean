module

public import Silmaril.SSA.KrishnaswamiDec16.Std.ExampleLock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/ExampleLock.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAxD16 (thrD16 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_child2_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn) Fx.one)
      child2D16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn) eff2cD16) := by
  unfold child2D16 eff2cD16
  -- acquire: the level `0` of the lock is below the level `1` of the thread
  refine CDerOnD16.conseq ok μ (CDerOnD16.acquire ok μ (R := lockRD16.wk) (F := AssnD16.emp) (v := .var .z)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by rw [halfF_assnD16, star_empD16]))
  -- write
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.write) (.pair (.var (.s .z)) (numTD16 1)) .unit
    (F := ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
      (heldAD16 (1 / 2) half_pos' half_le_one (.var .z) lockRD16.wk)).star AssnD16.emp) ?_)
    (entails_of_eqD16 (by
      rw [lockR_assn₁D16, write_preAtD16]
      exact star_acqD16 _ _ _ _))
  -- release: `x ↦ 1` entails `x ↦ −`
  refine CDerOnD16.conseq ok μ (CDerOnD16.release ok μ (R := lockRD16.wk.wk) (F := AssnD16.emp) (v := .var (.s .z))
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var (.s (.s .z))) (numTD16 1)))
      (((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
        (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s .z)) lockRD16.wk.wk)).star AssnD16.emp)
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _))
      (by rw [write_postAtD16, pt_wk_numD16, wk_starD16, wk_starD16, obsA_wkD16, cellA_wkD16, wk_empD16])
      (by
        rw [lockR_assn₂D16]
        exact (star_acqD16 _ _ _ _).symm))
  -- the exit
  refine CDerOnD16.conseq ok μ (P := (Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn)
    (CDerOnD16.exit (fun _ h => h.1) μ .unit (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eqD16 ?_)
  show ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insertD16, star_empD16, assn_wkD16, halfF_assnD16, cellA_wkD16]

theorem proof_rest2W_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (.arr (Ty.base SBase.val)
        ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)))))
      rest2WD16
      ((liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
          (handleD16 (.var (.s .z)) halfFD16.wk.wk)))
      (SFx.both SFx.one (SFx.both SFx.nbOnly (SFx.both SFx.none
        (SFx.both SFx.nbOnly (SFx.both SFx.detNb SFx.one)))))) := by
  unfold rest2WD16
  -- read, at the value `v'`
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok (Sg := specsD16 𝔸) μ (f := SEOpD16.read)
    (.var (.s (.s (.s .z)))) (.var .z)
    (F := ((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
      (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
      (handleD16 (.var (.s .z)) halfFD16.wk.wk)) ?_)
    (entails_of_eqD16 rfl)
  -- release: `v = v' ∧ x ↦ v'` entails `x ↦ −`
  refine CDerOnD16.conseq ok μ (CDerOnD16.release ok μ (R := lockRD16.wk.wk.wk.wk)
    (F := handleD16 (.var (.s (.s .z))) halfFD16.wk.wk.wk) (v := .var (.s (.s (.s .z))))
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_frameD16
      (liftAD16 _ (((specsD16 𝔸).sp SEOpD16.read).postAt (.var (.s (.s (.s .z)))) (.var .z)))
      (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockRD16.wk.wk.wk.wk)).star
        (handleD16 (.var (.s (.s .z))) halfFD16.wk.wk.wk))
      (liftA_monoD16 (Entails.trans'D16 (entails_of_eqD16 (read_postAtD16 _ _))
        (Entails.trans'D16 (and_entails_rightD16 _ _)
          (Entails.trans'D16 (entails_of_eqD16 (pt_wk_varD16 _ _)) (pt_entails_ptAnyD16 _ _)))))
      (by rw [wk_starD16, wk_starD16, obsA_wkD16, cellA_wkD16, handle_wkD16])
      (by
        rw [lockR_assn₄D16]
        exact (star_acqD16 _ _ _ _).symm))
  -- join: the level `1` of the child is below `⊤`, and the lockset is empty
  refine CDerOnD16.conseq ok μ (CDerOnD16.joinObs (fun _ h => h.1) μ (Q := halfFD16.wk.wk.wk)
    (F := lockAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockRD16.wk.wk.wk.wk)
    (v := .var (.s (.s .z))) (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eqD16 (by
      show ((Ref.obsAD16 (thrD16 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insertD16]
      exact star_right_commD16 _ _ _))
  -- destroy: the two halves of the lock
  refine CDerOnD16.conseq ok μ (CDerOnD16.destroy ok μ (R := lockRD16.wk.wk.wk.wk) (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)
    (v := .var (.s (.s (.s .z)))) ?_)
    (entails_of_eqD16 (by
      rw [assn_wkD16, assn_wkD16, assn_wkD16, halfF_assnD16, cellA_wkD16, cellA_wkD16, cellA_wkD16, lockA_halfD16,
        star_assocD16]
      exact star_commD16 _ _))
  -- free
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.free) (.var (.s (.s (.s (.s .z))))) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [lockR_assn₄D16, free_preAtD16]))
  -- the exit
  refine CDerOnD16.conseq ok μ (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star AssnD16.emp)
    (CDerOnD16.exit (fun _ h => h.1) μ (.var (.s .z)) (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eqD16 (by
      rw [free_postAtD16, liftA_empD16, obsA_wkD16]
      exact star_commD16 _ _))

theorem proof_prog2_derD16 (μ : Mode) :
    CDerOnD16 (specsD16 𝔸) (effD16 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)
      prog2D16 (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff2D16) := by
  unfold prog2D16 eff2D16
  -- alloc
  refine CDerOnD16.conseq ok μ (CDerOnD16.op ok μ (f := SEOpD16.alloc) (numTD16 0) .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  -- newlock: `x ↦ 0` entails `x ↦ −`
  refine CDerOnD16.conseq ok μ (CDerOnD16.newlock ok μ (R := lockRD16) (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)
    (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var .z) (numTD16 0))) (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _)) (by rw [alloc_postAt_numD16, obsA_wkD16])
      (by rw [lockR_assnD16]))
  -- fork: the child takes a half of the lock
  refine CDerOnD16.conseq ok μ (CDerOnD16.forkObs (fun _ h => h.1) μ (P := halfFD16) (Q := halfFD16)
    (F := (lockAD16 (1 / 2) half_pos' half_le_one (.var .z) lockRD16.wk).star
      (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅))
    (Φ := AssnD16.top) AssnD16.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_preciseD16 _) (fun _ _ => thr_noHeldD16 _)
    (CDerOnD16.conseq ok μ (proof_child2_derD16 μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eqD16 (by rw [lockA_halfD16, halfF_assnD16, obsA_wkD16, star_assocD16]))
  -- acquire: the level `0` of the lock is below `⊤`
  refine CDerOnD16.conseq ok μ (CDerOnD16.acquire ok μ (R := lockRD16.wk.wk) (F := handleD16 (.var .z) halfFD16.wk)
    (v := .var (.s .z)) (m := ⊤) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by
      rw [wk_starD16, cellA_wkD16, obsA_wkD16]
      exact star_rotateD16 _ _ _))
  -- ∃: the value of the cell
  refine CDerOnD16.conseq ok μ (CDerOnD16.exReg ok μ (r := rest2D16)
    (P := (liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
      (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
        (handleD16 (.var (.s .z)) halfFD16.wk.wk))) (proof_rest2W_derD16 μ))
    (entails_of_eqD16 (by
      rw [lockR_assn₂D16, star_acqD16, ptAny_eq_exD16, liftA_exD16, ex_starD16, wk_starD16, wk_starD16, obsA_wkD16,
        cellA_wkD16, handle_wkD16]
      rfl))

theorem proof_prog2_runD16 :
    (modelD16 𝔸).M.withSched.Triple (run2D16 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16)
        (Obs.obs ⊤ ∅))) :=
  CDerOnD16.run_triple_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h => h.1 rfl) (fun h => h.2 rfl) (proof_prog2_derD16 (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog2_totalD16 :
    (modelD16 𝔸).M.withSched.TripleTotal (run2D16 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post2D16)) :=
  CDerOnD16.run_tripleTotal_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16
    (fun h => h.1 rfl) (fun h => h.2 rfl) (proof_prog2_derD16 (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

end

end Std

end SSA
