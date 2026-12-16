module

public import Silmaril.SSA.Krishnaswami9BA.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Std.Eff.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/ExampleLock.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem Graded.proof_child2_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn) Fx.one)
      child29BA ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn) eff2c9BA) := by
  lg_simp
  unfold child29BA eff2c9BA
  -- acquire: the level `0` of the lock is below the level `1` of the thread
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.acquire ok μ (R := lockRD16.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by lg_simp; rw [halfF_assnD16, star_empD16]))
  -- write
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.write) _ .unit
    (F := ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
      (heldAD16 (1 / 2) half_pos' half_le_one (.var .z) lockRD16.wk)).star AssnD16.emp) ?_)
    (entails_of_eqD16 (by
      lg_simp; rw [lockR_assn₁D16, write_preAtD16]
      exact star_acqD16 _ _ _ _))
  -- release: `x ↦ 1` entails `x ↦ −`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.release ok μ (R := lockRD16.wk.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var (.s (.s .z))) (numTD16 1)))
      (((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
        (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s .z)) lockRD16.wk.wk)).star AssnD16.emp)
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _))
      (by lg_simp; rw [write_postAtD16, pt_wk_numD16, wk_starD16, wk_starD16, obsA_wkD16, cellA_wkD16, wk_empD16])
      (by
        rw [lockR_assn₂D16]
        exact (star_acqD16 _ _ _ _).symm))
  -- the exit
  refine Graded.CDerOn.conseq ok μ (P := (Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.wk.assn)
    (Graded.CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eqD16 ?_)
  show ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insertD16, star_empD16, assn_wkD16, halfF_assnD16, cellA_wkD16]
  lg_simp

theorem Graded.proof_rest2W_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (LTyRD16.wk (.arr (Ty.base SBase.val)
        ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)))))
      rest2W9BA
      ((liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
          (handleD16 (.var (.s .z)) halfFD16.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) := by
  unfold rest2W9BA
  -- read, at the value `v'`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok (Sg := specsD16 𝔸) μ (f := SEOpD16.read)
    _ (.var .z)
    (F := ((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
      (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
      (handleD16 (.var (.s .z)) halfFD16.wk.wk)) ?_)
    (entails_of_eqD16 rfl)
  -- release: `v = v' ∧ x ↦ v'` entails `x ↦ −`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.release ok μ (R := lockRD16.wk.wk.wk.wk)
    (F := handleD16 (.var (.s (.s .z))) halfFD16.wk.wk.wk)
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
      (by lg_simp; rw [wk_starD16, wk_starD16, obsA_wkD16, cellA_wkD16, handle_wkD16]; rfl)
      (by
        rw [lockR_assn₄D16]
        exact (star_acqD16 _ _ _ _).symm))
  -- join: the level `1` of the child is below `⊤`, and the lockset is empty
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.joinObs (fun _ h => h.1) μ (Q := halfFD16.wk.wk.wk)
    (F := lockAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s (.s .z)))) lockRD16.wk.wk.wk.wk)
    (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eqD16 (by
      show ((Ref.obsAD16 (thrD16 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insertD16]
      exact star_right_commD16 _ _ _))
  -- destroy: the two halves of the lock
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.destroy ok μ (R := lockRD16.wk.wk.wk.wk) (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)
    ?_)
    (entails_of_eqD16 (by
      rw [assn_wkD16, assn_wkD16, assn_wkD16, halfF_assnD16, cellA_wkD16, cellA_wkD16, cellA_wkD16, lockA_halfD16,
        star_assocD16]
      exact star_commD16 _ _))
  -- free
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.free) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eqD16 (by lg_simp; rw [lockR_assn₄D16, free_preAtD16]; rfl))
  -- the exit
  refine Graded.CDerOn.conseq ok μ (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star AssnD16.emp)
    (Graded.CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eqD16 (by
      rw [free_postAtD16, liftA_empD16, obsA_wkD16]
      exact star_commD16 _ _))

theorem Graded.proof_prog2_der (μ : Mode) :
    Graded.CDerOn (specsD16 𝔸) (Graded.eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr (Ty.base SBase.val) ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16) Fx.one)
      prog29BA (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) eff29BA) := by
  unfold prog29BA eff29BA
  -- alloc
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.op ok μ (f := SEOpD16.alloc) _ .unit
    (F := Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eqD16 (by rw [alloc_preAtD16, liftA_empD16, emp_starD16]))
  -- newlock: `x ↦ 0` entails `x ↦ −`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.newlock ok μ (R := lockRD16) (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)
    (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) ?_)
    (entails_frameD16 (liftAD16 _ (ptD16 (.var .z) (numTD16 0))) (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅)
      (liftA_monoD16 (pt_entails_ptAnyD16 _ _)) (by lg_simp; rw [alloc_postAt_numD16, obsA_wkD16])
      (by rw [lockR_assnD16]))
  -- fork: the child takes a half of the lock
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.forkObs (fun _ h => h.1) μ (P := halfFD16) (Q := halfFD16)
    (F := (lockAD16 (1 / 2) half_pos' half_le_one (.var .z) lockRD16.wk).star
      (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅))
    (Φ := AssnD16.top) AssnD16.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_preciseD16 _) (fun _ _ => thr_noHeldD16 _)
    (Graded.CDerOn.conseq ok μ (Graded.proof_child2_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eqD16 (by rw [lockA_halfD16, halfF_assnD16, obsA_wkD16, star_assocD16]))
  -- acquire: the level `0` of the lock is below `⊤`
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.acquire ok μ (R := lockRD16.wk.wk) (F := handleD16 (.var .z) halfFD16.wk)
    (m := ⊤) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by
      rw [wk_starD16, cellA_wkD16, obsA_wkD16]
      exact star_rotateD16 _ _ _))
  -- ∃: the value of the cell
  refine Graded.CDerOn.conseq ok μ (Graded.CDerOn.exReg ok μ (r := rest29BA)
    (P := (liftAD16 (thrD16 𝔸) (ptD16 (.var (.s (.s (.s .z)))) (.var .z))).star
      (((Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s (.s .z))) lockRD16.wk.wk.wk)).star
        (handleD16 (.var (.s .z)) halfFD16.wk.wk))) (Graded.proof_rest2W_der μ))
    (entails_of_eqD16 (by
      lg_simp; rw [lockR_assn₂D16, star_acqD16, ptAny_eq_exD16, liftA_exD16, ex_starD16, wk_starD16, wk_starD16, obsA_wkD16,
        cellA_wkD16, handle_wkD16]
      rfl))

theorem Graded.proof_prog2_run :
    (modelD16 𝔸).M.withSched.Triple (run29BA (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPostD16 ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2D16)
        (Obs.obs ⊤ ∅))) :=
  Graded.CDerOn.run_triple_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Graded.proof_prog2_der (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem Graded.proof_prog2_total :
    (modelD16 𝔸).M.withSched.TripleTotal (run29BA (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostTD16 post2D16)) :=
  Graded.CDerOn.run_tripleTotal_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (Graded.eff_actValid 𝔸)
    (fun h => h.1 rfl) (fun h => h.2 rfl) (Graded.proof_prog2_der (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

end

end Std

end SSA
