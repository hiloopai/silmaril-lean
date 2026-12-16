module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitDeadlock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitDeadlock.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace SC.Std

open _root_.SSA.Std

section Law

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 𝒟 W} {T : Ref.ThrModel I.toInterpretation 𝒩} {Γ : Ctx S}

theorem proof_heldA_split {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    heldA r (e ▸ add_pos hq hq') hr v R =
      (heldA q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockA q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) := by
  refine Assn.ext fun γ => Set.ext fun p => ?_
  have hj : Join
      (cellAt q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) true v R γ)
      (cellAt q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) false v R γ)
      (cellAt r (e ▸ add_pos hq hq') hr true v R γ) :=
    join_cell ⟨rfl, rfl, e, fun h => Bool.false_ne_true h.2, rfl⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(_, Obs.none), (_, Obs.none), ⟨rfl, rfl, h3⟩, ⟨rfl, rfl, h3⟩, ?_, ?_⟩
    · show Join _ _ p.1
      rw [h1]
      exact hj
    · show Join Obs.none Obs.none p.2
      rw [h2]
      exact Obs.join_none_left _
  · rintro ⟨p₁, p₂, ⟨h1, h1', h3⟩, ⟨h2, h2', -⟩, hj1, hj2⟩
    refine ⟨?_, ?_, h3⟩
    · show p.1 = _
      have hj1' : Join p₁.1 p₂.1 p.1 := hj1
      rw [h1, h2] at hj1'
      exact join_func hj1' hj
    · show p.2 = _
      have hj2' : Join p₁.2 p₂.2 p.2 := hj2
      rw [h1', h2'] at hj2'
      exact join_func hj2' (Obs.join_none_left _)

theorem proof_heldA_half (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    heldA 1 one_pos (le_refl 1) v R =
      (heldA (1 / 2) half_pos' half_le_one v R).star (lockA (1 / 2) half_pos' half_le_one v R) :=
  proof_heldA_split half_pos' half_pos' (le_refl 1) (by norm_num) v R

end Law

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx (thr 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_empR_assn : (empR (𝔸 := 𝔸)).assn = Ref.Assn.emp := fml_emp_assn 0

theorem proof_empR_assn₁ {A : sigD16.Ty} : ((empR (𝔸 := 𝔸)).wk (A := A)).assn = Ref.Assn.emp := by
  rw [Ref.assn_wk, proof_empR_assn, Ref.wk_emp]

theorem proof_empR_assn₂ {A B : sigD16.Ty} :
    (((empR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).assn = Ref.Assn.emp := by
  rw [Ref.assn_wk, proof_empR_assn₁, Ref.wk_emp]

theorem proof_halfE_assn : (halfE (𝔸 := 𝔸)).assn =
    lockA (1 / 2) half_pos' half_le_one (.var .z) empR.wk :=
  fml_lock_assn _ _ _ _ _ _ _

theorem proof_dlChild_der (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Ref.obsA (thr 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) := by
  unfold dlChild dlEffC
  lg_simp
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := empR.wk) (F := Ref.Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [proof_halfE_assn, Ref.star_emp]))
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := empR.wk) (F := Ref.Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq ok μ
    (P := (Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
    (CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [Ref.obsA_erase_insert, Ref.star_emp, proof_halfE_assn]
  lg_simp

theorem proof_dlProg_der :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Ref.Assn.emp) Fx.one)
      dlProg (Ref.obsA (thr 𝔸) [] ⊤ ∅) dlEff) := by
  unfold dlProg dlEff
  -- newlock
  refine CDerOn.conseq ok .part (CDerOn.newlock ok .part (R := empR)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) (fun _ _ => thr_precise _) (fun _ _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by rw [proof_empR_assn, Ref.emp_star]))
  -- acquire, of the whole lock
  refine CDerOn.conseq ok .part (CDerOn.acquire ok .part (R := empR.wk) (F := Ref.Assn.emp)
    (m := ⊤) (O := ∅) (x := 1) (hx := one_pos) (hx' := le_refl 1)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by
      rw [Ref.obsA_wk, Ref.star_emp]
      exact star_comm _ _))
  -- fork: `held_1` is `held_½ ∗ lock_½`, and the child takes `lock_½`
  refine CDerOn.conseq ok .part (CDerOn.forkObs (fun _ h => h.1) .part (P := halfE) (Q := halfE)
    (F := (heldA (1 / 2) half_pos' half_le_one (.var .z) empR.wk).star
      (Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅)))
    (Φ := Assn.top) Assn.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_precise _) (fun _ _ => thr_noHeld _)
    (CDerOn.conseq ok .part (proof_dlChild_der .part) fun _ _ hw => hw.1) ?_)
    (entails_of_eq (by
      lg_simp
      rw [proof_empR_assn₁, Ref.star_emp, Ref.star_emp, proof_heldA_half, proof_halfE_assn]
      ac_rfl))
  -- join: the parent holds the lock, and gets the half of the child
  refine CDerOn.conseq ok .part (CDerOn.join ok (Q := halfE.wk)
    (F := (heldA (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk).star
      (Ref.obsA (thr 𝔸) _ ⊤ (insert 0 ∅))) ?_)
    (entails_of_eq (by rw [Ref.wk_star, Ref.cellA_wk, Ref.obsA_wk]; rfl))
  -- release, of the half that is held
  refine CDerOn.conseq ok .part (CDerOn.release ok .part (R := empR.wk.wk)
    (F := lockA (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq (by
      lg_simp
      rw [Ref.assn_wk, proof_halfE_assn, Ref.cellA_wk, proof_empR_assn₂, Ref.star_emp]
      ac_rfl))
  -- destroy: the two halves of the lock
  refine CDerOn.conseq ok .part (CDerOn.destroy ok .part (R := empR.wk.wk)
    (F := Ref.obsA (thr 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eq (by
      show ((Ref.obsA (thr 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [Ref.obsA_erase_insert, Ref.lockA_half]
      ac_rfl))
  -- the exit
  refine CDerOn.conseq ok .part (P := (Ref.obsA (thr 𝔸) _ ⊤ ∅).star Ref.Assn.emp)
    (CDerOn.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eq (by
      rw [proof_empR_assn₂]
      exact star_comm _ _))

theorem proof_dlProg_deadlock (γ : (model 𝔸).env []) :
    Pool.Deadlock 𝔸 (model 𝔸).sig (thr 𝔸).Fml ((model 𝔸).lab (.arr .unit))
      ((dlProg (𝔸 := 𝔸)).den γ) := by
  unfold dlProg dlChild
  rw [Ref.CTm.den_newlock]
  refine ⟨_, _, rfl, fun ℓ => ?_⟩
  have e : ∀ (Γ : Ctx sigD16) (δ : (model 𝔸).env Γ),
      (thr 𝔸).lckN.nm ((model 𝔸).val
        (Tm.var Var.z : Tm sigD16 .pure (Ty.base SBase.lck :: Γ) (Ty.base SBase.lck))
        (δ, (thr 𝔸).lckN.of ℓ)) = ℓ := fun Γ δ => by
    rw [Ref.val_var_z]
  rw [Ref.CTm.den_acquire, Ref.CTm.den_fork]
  refine Pool.AtAcquire.intro (e _ _) (Pool.AtForkJoin.intro ?_ fun a => ?_)
  · rw [Sum.elim_inr, Ref.CTm.den_acquire, Tree.bind_node]
    exact ⟨_, _, e _ _, rfl⟩
  · rw [Sum.elim_inl, Ref.CTm.den_join]
    refine ⟨_, _, ?_, rfl⟩
    show (thr 𝔸).tidN.nm ((model 𝔸).val
      (Tm.var Var.z : Tm sigD16 .pure [Ty.base SBase.tid, Ty.base SBase.lck] (Ty.base SBase.tid))
      (_, (thr 𝔸).tidN.of a)) = a
    rw [Ref.val_var_z]

theorem proof_n3_not_nb : ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) := fun hu =>
  Pool.not_nbU_of_deadlock (proof_dlProg_deadlock PUnit.unit) (Pool.stopOk_empty none)
    (hu PUnit.unit (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ⟨rfl, rfl⟩
      (supp (PUnit.unit : (model 𝔸).env []) ∪
        supp (((emp, emp) : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)))
      Finset.subset_union_left Finset.subset_union_right)

theorem proof_n3_not_ro : ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) := fun hu =>
  Pool.not_roU_of_deadlock (proof_dlProg_deadlock PUnit.unit) (Pool.stopOk_empty none)
    (hu PUnit.unit (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ⟨rfl, rfl⟩
      (supp (PUnit.unit : (model 𝔸).env []) ∪
        supp (((emp, emp) : Part 𝔸 (Heap 𝔸) (thr 𝔸).Fml)))
      Finset.subset_union_left Finset.subset_union_right)

end

end SC.Std

end SSA.Designated
