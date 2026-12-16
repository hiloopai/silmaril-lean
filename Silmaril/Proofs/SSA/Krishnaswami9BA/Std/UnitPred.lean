module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/UnitPred.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyRD16 (thrD16 𝔸).parts Γ k} {r r' : CTm9BA (thrD16 𝔸) Γ ξ k .reg} {P : CAssnD16 (thrD16 𝔸) Γ}

theorem CDerOn9BA.proof_out_ro_std {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff9BA 𝔸).fx ε).has .ro)
    {γ : (modelD16 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (((∃ x : (modelD16 𝔸).lab k,
          (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
            (modelD16 𝔸).Mt.withSched.out
              (run (St.init (Tree.forget (Tree.ret x : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w) ∨
        (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          (modelD16 𝔸).Mt.withSched.out
            (run (St.init (Tree.forget (⊥ : (thrD16 𝔸).Tr ((modelD16 𝔸).lab k))))) w) ∧
      ¬ (modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) ∧
      ∃ O, (modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
        O.Nonempty :=
  ⟨CUnitReg.out_ro equivariantD16 noInventD16 Heap.w1
      (CDerOn9BA.unit_std hR hR' h hro) hp hj,
    CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
      (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 hR hR' h).1
      (CDerOn9BA.unit_nb_of_ro_std hR hR' h hro) hp hj⟩

theorem proof_unit_forkJoin_std {P₀ : CAssnD16 (thrD16 𝔸) Γ} (P Q : FmlInD16 (thrD16 𝔸) Γ)
    (c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    (hv : CValidReg9BA L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg9BA L (.slet (.lam r.wk) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ ↔ CUnitReg π (.slet (.lam r.wk) c) P₀ :=
  CLaw9BA.unit_iff equivariantD16 noInventD16 Heap.w1 localActD16 (sat_poolEq_proved9BA (𝔸 := 𝔸))
    (.forkJoin P Q c r) hv hv' π

theorem proof_unit_forkJoin_of_der {Ax : CAx9BA (thrD16 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssnD16 (thrD16 𝔸) Γ}
    (P Q : FmlInD16 (thrD16 𝔸) Γ) (c : CTm9BA (thrD16 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg)
    {ε ε' : (eff9BA 𝔸).E Γ}
    (h : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff9BA 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  (proof_unit_forkJoin_std P Q c r
    (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 hR hR' h).1
    (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 hR hR' h').1 π).2
    (CDerOn9BA.unit_std hR hR' h' hπ)

theorem proof_ceqReg_acquire_release_le_std (v : Tm sigD16 .pure ξ.ctx (.base (thrD16 𝔸).lck))
    (r : CTm9BA (thrD16 𝔸) Γ ξ k .reg) (hv : CValidReg9BA L (.acquire v (.release v r)) P)
    (hv' : CValidReg9BA L r P) :
    CEqReg9BA (poolEqD16 𝔸) L (CTm9BA.choice (.acquire v (.release v r)) r) r P :=
  ceqReg_poolEq_le_iff.2 ⟨hv, hv', poolLeAt_acquire_release v r hv hv'⟩

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_n1L_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) := by
  unfold n1Ty n1L n1Pre
  lg_simp
  refine CDerOn9BA.conseq ok μ (CDerOn9BA.acquire ok μ (R := lockRD16.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eqD16 (by lg_simp; rw [halfF_assnD16, star_empD16]))
  refine CDerOn9BA.conseq ok μ (CDerOn9BA.release ok μ (R := lockRD16.wk) (F := AssnD16.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeldD16 _) ?_)
    (entails_of_eqD16 rfl)
  refine CDerOn9BA.conseq ok μ
    (P := (Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfFD16.assn)
    (CDerOn9BA.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eqD16 ?_)
  show ((Ref.obsAD16 (thrD16 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insertD16, star_empD16, halfF_assnD16]
  lg_simp

theorem proof_n1R_der {Ax : CAx9BA (thrD16 𝔸)} (μ : Mode) :
    CDerOn9BA (specsD16 𝔸) (eff9BA 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ n1Ty n1R n1Pre Fx.one) :=
  CDerOn9BA.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

theorem proof_n1L_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (fun h => h.1 rfl)
    (fun h => h.2 rfl) (proof_n1L_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1R_valid : CValidReg9BA (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (fun h => h.1 rfl)
    (fun h => h.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1Pre_sat (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) :
    ((n1Pre (𝔸 := 𝔸)).sat γ).Nonempty := by
  unfold n1Pre
  rw [halfF_assnD16]
  exact ⟨(cellAtD16 (1 / 2) half_pos' half_le_one false (.var .z) lockRD16.wk γ,
      Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
    (emp, Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
    (cellAtD16 (1 / 2) half_pos' half_le_one false (.var .z) lockRD16.wk γ,
    Obs.none), ⟨rfl, rfl⟩, ⟨rfl, rfl, thr_preciseD16 _⟩,
    prod_join_iff.2 ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩

theorem proof_n1_le : CEqReg9BA (poolEqD16 𝔸) n1Ty (CTm9BA.choice n1L n1R) n1R n1Pre :=
  proof_ceqReg_acquire_release_le_std _ _ proof_n1L_valid proof_n1R_valid

theorem proof_n1_eff : CEffReg9BA (effSemD16 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  (Ref.CDerOn9BA.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_validD16 (fun h => h.1 rfl)
    (fun h => h.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).2

theorem proof_n1_unit (π : Pred) : CUnitReg π (CTm9BA.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre := by
  refine (CEqReg9BA.unit_iff equivariantD16 noInventD16 Heap.w1 localActD16 proof_n1_le π).2 ?_
  cases π with
  | ro => exact CEffReg9BA.unit proof_n1R_valid proof_n1_eff (π := .ro) trivial
  | det => exact CEffReg9BA.unit proof_n1R_valid proof_n1_eff (π := .det) trivial
  | nb => exact CEffReg9BA.unit_nb_of_ro proof_n1R_valid proof_n1_eff trivial

theorem proof_n1_not_effAt (π : Pred)
    (γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) (D : Finset 𝔸)
    (q : LPart 𝔸 (Heap 𝔸) (thrD16 𝔸).Fml) :
    ¬ EffAtD16 (effSemD16 𝔸) π n1Ty γ D ((CTm9BA.choice (n1L (𝔸 := 𝔸)) n1R).den γ) q :=
  not_effAt_choice_acquire _ π _ _ _ γ D q

theorem proof_n1_not_eff {δ : Fx} {π : Pred} (hπ : δ.has π) :
    ¬ CEffReg9BA (effSemD16 𝔸) (n1Ty (𝔸 := 𝔸)) (CTm9BA.choice n1L n1R) n1Pre δ := fun h => by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  let γ : (modelD16 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc] := ((PUnit.unit, ℓ), ℓ)
  obtain ⟨q, hq⟩ := proof_n1Pre_sat γ
  exact proof_n1_not_effAt π γ (supp γ ∪ supp q.1) q
    (h π hπ γ q hq _ Finset.subset_union_left Finset.subset_union_right)

end

end Std

end SSA
