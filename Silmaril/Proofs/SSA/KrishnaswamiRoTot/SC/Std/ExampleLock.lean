module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.Closed.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/ExampleLock.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (equivariantD16 noInventD16 localActD16 SEOpD16 numTD16 SBase)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Designated.Ref.CAx (thr 𝔸)}

theorem proof_child2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr .unit ((Designated.Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn) Fx.one)
      child2 ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.lck, Ty.base SBase.loc]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn) SSA.Std.eff2c9BA) := by
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  unfold child2 SSA.Std.eff2c9BA
  refine CDerOn.conseq (by decide) μ (CDerOn.acquire (by decide) μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [halfF_assn, star_emp]; rfl))
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.write) _ .unit
    (F := ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
      (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var .z) lockR.wk)).star Assn.emp) ?_)
    (entails_of_eq (by
      dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [lockR_assn₁, write_preAt]
      exact star_acq _ _ _ _))
  refine CDerOn.conseq (by decide) μ (CDerOn.release (by decide) μ (R := lockR.wk.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos')
    (hx' := SSA.Std.half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var (.s (.s .z))) (numTD16 1)))
      (((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) (insert 0 ∅)).star
        (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s .z)) lockR.wk.wk)).star Assn.emp)
      (liftA_mono (pt_entails_ptAny _ _))
      (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [write_postAt, pt_wk_num, wk_star, wk_star, obsA_wk, cellA_wk, wk_emp]; rfl)
      (by
        rw [lockR_assn₂]
        exact (star_acq _ _ _ _).symm))
  refine CDerOn.conseq (by decide) μ (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.wk.assn)
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, assn_wk, halfF_assn, cellA_wk]
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  rfl

theorem proof_rest2W_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (LTyR.wk (LTyR.wk (LTyR.wk (LTyR.wk (.arr (Ty.base SBase.val)
        ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)))))
      rest2W
      ((liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
        (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
          (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
          (handle (.var (.s .z)) halfF.wk.wk)))
      (Fx.both Fx.one (Fx.both Fx.nbOnly (Fx.both Fx.none
        (Fx.both Fx.nbOnly (Fx.both Fx.detNb Fx.one)))))) := by
  unfold rest2W
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) (Sg := specs 𝔸) μ (f := SEOpD16.read)
    _ (.var .z)
    (F := ((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
      (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
      (handle (.var (.s .z)) halfF.wk.wk)) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq (by decide) μ (CDerOn.release (by decide) μ (R := lockR.wk.wk.wk.wk)
    (F := handle (.var (.s (.s .z))) halfF.wk.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos')
    (hx' := SSA.Std.half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_frame
      (liftA _ (((specs 𝔸).sp SEOpD16.read).postAt (.var (.s (.s (.s .z)))) (.var .z)))
      (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)).star
        (handle (.var (.s (.s .z))) halfF.wk.wk.wk))
      (liftA_mono (Entails.trans' (entails_of_eq (read_postAt _ _))
        (Entails.trans' (and_entails_right _ _)
          (Entails.trans' (entails_of_eq (pt_wk_var _ _)) (pt_entails_ptAny _ _)))))
      (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [wk_star, wk_star, obsA_wk, cellA_wk, handle_wk]; rfl)
      (by
        rw [lockR_assn₄]
        exact (star_acq _ _ _ _).symm))
  refine CDerOn.conseq (by decide) μ (CDerOn.joinObs (fun _ h => h.1.1) μ (Q := halfF.wk.wk.wk)
    (F := lockA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s (.s .z)))) lockR.wk.wk.wk.wk)
    (m := ⊤) (O := ∅)
    ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩ ?_)
    (entails_of_eq (by
      show ((Designated.Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insert]
      exact star_right_comm _ _ _))
  refine CDerOn.conseq (by decide) μ (CDerOn.destroy (by decide) μ (R := lockR.wk.wk.wk.wk) (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)
    ?_)
    (entails_of_eq (by
      rw [assn_wk, assn_wk, assn_wk, halfF_assn, cellA_wk, cellA_wk, cellA_wk, lockA_half,
        star_assoc]
      exact star_comm _ _))
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.free) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [lockR_assn₄, free_preAt]; rfl))
  refine CDerOn.conseq (by decide) μ (P := (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅).star Assn.emp)
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [free_postAt, liftA_emp, obsA_wk]
      exact star_comm _ _))

theorem proof_prog2_der (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1) (.reg μ
      (.arr (Ty.base SBase.val) ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2) Fx.one)
      prog2 (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) SSA.Std.eff29BA) := by
  unfold prog2 SSA.Std.eff29BA
  refine CDerOn.conseq (by decide) μ (CDerOn.opL (by decide) μ (f := SEOpD16.alloc) _ .unit
    (F := Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅) ?_)
    (entails_of_eq (by rw [alloc_preAt, liftA_emp, emp_star]))
  refine CDerOn.conseq (by decide) μ (CDerOn.newlock (by decide) μ (R := lockR) (F := Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)
    (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) ?_)
    (entails_frame (liftA _ (pt (.var .z) (numTD16 0))) (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅)
      (liftA_mono (pt_entails_ptAny _ _)) (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [alloc_postAt_num, obsA_wk])
      (by rw [lockR_assn]))
  refine CDerOn.conseq (by decide) μ (CDerOn.forkObs (fun _ h => h.1.1) μ (P := halfF) (Q := halfF)
    (F := (lockA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var .z) lockR.wk).star
      (Designated.Ref.obsA (thr 𝔸) _ ⊤ ∅))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq (by decide) μ (proof_child2_der μ) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by rw [lockA_half, halfF_assn, obsA_wk, star_assoc]))
  refine CDerOn.conseq (by decide) μ (CDerOn.acquire (by decide) μ (R := lockR.wk.wk) (F := handle (.var .z) halfF.wk)
    (m := ⊤) (O := ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [wk_star, cellA_wk, obsA_wk]
      exact star_rotate _ _ _))
  refine CDerOn.conseq (by decide) μ (CDerOn.exReg (by decide) μ (r := rest2)
    (P := (liftA (thr 𝔸) (pt (.var (.s (.s (.s .z)))) (.var .z))).star
      (((Designated.Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)).star
        (heldA (1 / 2) SSA.Std.half_pos' SSA.Std.half_le_one (.var (.s (.s .z))) lockR.wk.wk.wk)).star
        (handle (.var (.s .z)) halfF.wk.wk))) (proof_rest2W_der μ))
    (entails_of_eq (by
      dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [lockR_assn₂, star_acq, ptAny_eq_ex, liftA_ex, ex_star, wk_star, wk_star, obsA_wk,
        cellA_wk, handle_wk]
      rfl))

theorem proof_prog2_run :
    (model 𝔸).M.withSched.Triple (run2 (𝔸 := 𝔸)) {emp}
      (Machine.plus (exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base SBase.val] ⊤ ∅).star post2)
        (Obs.obs ⊤ ∅))) :=
  CDerOn.run_triple_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl) (fun _ h => h.1.2 rfl)
    (proof_prog2_der (Ax := fun _ _ _ _ => False) .part)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog2_total :
    (model 𝔸).M.withSched.TripleTotal (run2 (𝔸 := 𝔸)) {emp} (Machine.plus (exitPostT post2)) :=
  CDerOn.run_tripleTotal_model equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl) (fun _ h => h.1.2 rfl)
    (proof_prog2_der (Ax := fun _ _ _ _ => False) .tot)
    fun h hh => by
      obtain rfl := hh
      exact ⟨rfl, rfl⟩

theorem proof_prog2_runs (g : Heap 𝔸) :
    ¬ (model 𝔸).M.withSched.Faults (run2 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Diverges (run2 (𝔸 := 𝔸)) g ∧
    ¬ (model 𝔸).M.withSched.Blocked (run2 (𝔸 := 𝔸)) g := by
  have hj : Join (emp : Heap 𝔸) g g := join_comm (join_emp g)
  obtain ⟨hT, hD⟩ := proof_prog2_total (𝔸 := 𝔸)
  exact ⟨(hT emp rfl g g hj).1, (hD emp rfl g g hj).1, (hD emp rfl g g hj).2⟩

end

end SSA.V029ee33c.SC.Std
