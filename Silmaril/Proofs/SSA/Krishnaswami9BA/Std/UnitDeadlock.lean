module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitDeadlock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/UnitDeadlock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

section Law

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.ModelD16 𝔸 S W} {T : Ref.ThrModelD16 I} {Γ : Ctx S}

theorem proof_heldA_split9BA {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    heldAD16 r (e ▸ add_pos hq hq') hr v R =
      (heldAD16 q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockAD16 q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) := by
  refine AssnD16.ext fun γ => Set.ext fun p => ?_
  have hj : Join
      (cellAtD16 q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) true v R γ)
      (cellAtD16 q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) false v R γ)
      (cellAtD16 r (e ▸ add_pos hq hq') hr true v R γ) :=
    join_cellD16 ⟨rfl, rfl, e, fun h => Bool.false_ne_true h.2, rfl⟩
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

theorem proof_heldA_half (v : Tm S .pure Γ (.base T.lck)) (R : FmlInD16 T Γ) :
    heldAD16 1 one_pos (le_refl 1) v R =
      (heldAD16 (1 / 2) half_pos' half_le_one v R).star (lockAD16 (1 / 2) half_pos' half_le_one v R) :=
  proof_heldA_split9BA half_pos' half_pos' (le_refl 1) (by norm_num) v R

end Law

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_empR_assn : (empR (𝔸 := 𝔸)).assn = AssnD16.emp := fml_emp_assnD16 0

theorem proof_empR_assn₁ {A : sigD16.Ty} : ((empR (𝔸 := 𝔸)).wk (A := A)).assn = AssnD16.emp := by
  rw [assn_wkD16, proof_empR_assn, wk_empD16]

theorem proof_empR_assn₂ {A B : sigD16.Ty} :
    (((empR (𝔸 := 𝔸)).wk (A := A)).wk (A := B)).assn = AssnD16.emp := by
  rw [assn_wkD16, proof_empR_assn₁, wk_empD16]

theorem proof_halfE_assn : (halfE (𝔸 := 𝔸)).assn =
    lockAD16 (1 / 2) half_pos' half_le_one (.var .z) empR.wk :=
  fml_lock_assnD16 _ _ _ _ _ _ _

theorem proof_dlChild_der (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit, Ty.base SBase.lck]
        ((1 : ℕ) : WithTop ℕ) ∅).star halfE.wk.assn) Fx.one)
      dlChild ((Ref.obsAD16 (thrD16 𝔸) [Ty.base SBase.lck] ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
      dlEffC) := by
  unfold dlChild dlEffC
  lg_simp
  refine CDerOn9BA.conseq ok μ (CDerOn9BA.acquire ok μ (R := empR.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by lg_simp; rw [proof_halfE_assn, star_empD16]))
  refine CDerOn9BA.conseq ok μ (CDerOn9BA.release ok μ (R := empR.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 rfl)
  refine CDerOn9BA.conseq ok μ
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfE.assn)
    (CDerOn9BA.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eqD16 ?_)
  show ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insertD16, star_empD16, proof_halfE_assn]
  lg_simp

theorem proof_dlProg_der :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg .part
      (.arr .unit ((Ref.obsAD16 (thrD16 𝔸) [.unit] ⊤ ∅).star AssnD16.emp) Fx.one)
      dlProg (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) dlEff) := by
  unfold dlProg dlEff
  -- newlock
  refine CDerOn9BA.conseq ok .part (CDerOn9BA.newlock ok .part (R := empR)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) (fun _ _ => thr_preciseD16 _) (fun _ _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 (by rw [proof_empR_assn, emp_starD16]))
  -- acquire, of the whole lock
  refine CDerOn9BA.conseq ok .part (CDerOn9BA.acquire ok .part (R := empR.wk) (F := AssnD16.emp)
    (m := ⊤) (O := ∅) (x := 1) (hx := one_pos) (hx' := le_refl 1)
    (fun _ => ⟨WithTop.coe_lt_top _, fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by
      rw [obsA_wkD16, star_empD16]
      exact star_commD16 _ _))
  -- fork: `held_1` is `held_½ ∗ lock_½`, and the child takes `lock_½`
  refine CDerOn9BA.conseq ok .part (CDerOn9BA.forkObs (fun _ h => h.1) .part (P := halfE) (Q := halfE)
    (F := (heldAD16 (1 / 2) half_pos' half_le_one (.var .z) empR.wk).star
      (Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅)))
    (Φ := AssnD16.top) AssnD16.isPure_top (fun _ _ _ => trivial)
    (fun _ _ => thr_preciseD16 _) (fun _ _ => thr_noHeldD16 _)
    (CDerOn9BA.conseq ok .part (proof_dlChild_der .part) fun _ _ hw => hw.1) ?_)
    (entails_of_eqD16 (by
      lg_simp
      rw [proof_empR_assn₁, star_empD16, star_empD16, proof_heldA_half, proof_halfE_assn]
      ac_rfl))
  -- join: the parent holds the lock, and gets the half of the child
  refine CDerOn9BA.conseq ok .part (CDerOn9BA.join ok (Q := halfE.wk)
    (F := (heldAD16 (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk).star
      (Ref.obsAD16 (thrD16 𝔸) _ ⊤ (insert 0 ∅))) ?_)
    (entails_of_eqD16 (by rw [wk_starD16, cellA_wkD16, obsA_wkD16]; rfl))
  -- release, of the half that is held
  refine CDerOn9BA.conseq ok .part (CDerOn9BA.release ok .part (R := empR.wk.wk)
    (F := lockAD16 (1 / 2) half_pos' half_le_one (.var (.s .z)) empR.wk.wk)
    (m := ⊤) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 (by
      lg_simp
      rw [assn_wkD16, proof_halfE_assn, cellA_wkD16, proof_empR_assn₂, star_empD16]
      ac_rfl))
  -- destroy: the two halves of the lock
  refine CDerOn9BA.conseq ok .part (CDerOn9BA.destroy ok .part (R := empR.wk.wk)
    (F := Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅) ?_)
    (entails_of_eqD16 (by
      show ((Ref.obsAD16 (thrD16 𝔸) _ ⊤ ((insert 0 (∅ : Finset ℕ)).erase 0)).star _).star _ = _
      rw [obsA_erase_insertD16, lockA_halfD16]
      ac_rfl))
  -- the exit
  refine CDerOn9BA.conseq ok .part (P := (Ref.obsAD16 (thrD16 𝔸) _ ⊤ ∅).star AssnD16.emp)
    (CDerOn9BA.exit (fun _ h => h.1) .part _ (Fx.le_refl _) fun γ q hq => hq)
    (entails_of_eqD16 (by
      rw [proof_empR_assn₂]
      exact star_commD16 _ _))

theorem proof_dlProg_deadlock (γ : (modelD16 𝔸).env []) :
    Pool.Deadlock 𝔸 (modelD16 𝔸).sig (thrD16 𝔸).Fml ((modelD16 𝔸).lab (.arr .unit))
      ((dlProg (𝔸 := 𝔸)).den γ) := by
  unfold dlProg dlChild
  rw [CTm9BA.den_newlock]
  refine ⟨_, _, rfl, fun ℓ => ?_⟩
  have e : ∀ (Γ : Ctx sigD16) (δ : (modelD16 𝔸).env Γ),
      (thrD16 𝔸).lckN.nm ((modelD16 𝔸).val
        (Tm.var Var.z : Tm sigD16 .pure (Ty.base SBase.lck :: Γ) (Ty.base SBase.lck))
        (δ, (thrD16 𝔸).lckN.of ℓ)) = ℓ := fun Γ δ => by
    rw [Ref.val_var_zD16]
  rw [CTm9BA.den_acquire, CTm9BA.den_fork]
  refine Pool.AtAcquire.intro (e _ _) (Pool.AtForkJoin.intro ?_ fun a => ?_)
  · rw [Sum.elim_inr, CTm9BA.den_acquire, Tree.bind_node]
    exact ⟨_, _, e _ _, rfl⟩
  · rw [Sum.elim_inl, CTm9BA.den_join]
    refine ⟨_, _, ?_, rfl⟩
    show (thrD16 𝔸).tidN.nm ((modelD16 𝔸).val
      (Tm.var Var.z : Tm sigD16 .pure [Ty.base SBase.tid, Ty.base SBase.lck] (Ty.base SBase.tid))
      (_, (thrD16 𝔸).tidN.of a)) = a
    rw [Ref.val_var_zD16]

theorem proof_n3_not_nb : ¬ CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) := fun hu =>
  Pool.not_nbU_of_deadlock (proof_dlProg_deadlock PUnit.unit) (Pool.stopOk_empty none)
    (hu PUnit.unit (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ⟨rfl, rfl⟩
      (supp (PUnit.unit : (modelD16 𝔸).env []) ∪
        supp (((emp, emp) : Part 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml)))
      Finset.subset_union_left Finset.subset_union_right)

theorem proof_n3_not_ro : ¬ CUnitReg .ro (dlProg (𝔸 := 𝔸)) (Ref.obsAD16 (thrD16 𝔸) [] ⊤ ∅) := fun hu =>
  Pool.not_roU_of_deadlock (proof_dlProg_deadlock PUnit.unit) (Pool.stopOk_empty none)
    (hu PUnit.unit (((emp, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ⟨rfl, rfl⟩
      (supp (PUnit.unit : (modelD16 𝔸).env []) ∪
        supp (((emp, emp) : Part 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml)))
      Finset.subset_union_left Finset.subset_union_right)

end

end Std

end SSA
