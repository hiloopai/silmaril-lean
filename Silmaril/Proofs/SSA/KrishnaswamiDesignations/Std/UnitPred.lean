module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.UnitPred.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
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

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

theorem CDerOn.proof_out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (((∃ x : (model 𝔸).lab k,
          (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
            (model 𝔸).Mt.withSched.out
              (run (St.init (Tree.forget (Tree.ret x : (thr 𝔸).Tr ((model 𝔸).lab k))))) w) ∨
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          (model 𝔸).Mt.withSched.out
            (run (St.init (Tree.forget (⊥ : (thr 𝔸).Tr ((model 𝔸).lab k))))) w) ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) ∧
      ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
        O.Nonempty :=
  ⟨CUnitReg.out_ro equivariantD16 noInventD16 Heap.w1
      (CDerOn.unit_std hR hR' h hro) hp hj,
    CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
      (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
        hR hR' h).1
      (CDerOn.unit_nb_of_ro_std hR hR' h hro) hp hj⟩

theorem CDerOn.proof_out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff 𝔸).fx ε).has .nb)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
    (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h).1
    (CDerOn.unit_std hR hR' h hnb) hp hj

theorem proof_unit_forkJoin_std {P₀ : CAssn (thr 𝔸) Γ} (P Q : FmlIn (thr 𝔸) Γ)
    (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    (hv : CValidReg L (.fork P Q c (.join (.var .z) r.wk)) P₀)
    (hv' : CValidReg L (.slet (.lam r.wk) c) P₀) (π : Pred) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ ↔ CUnitReg π (.slet (.lam r.wk) c) P₀ :=
  CLaw.unit_iff equivariantD16 noInventD16 Heap.w1 localActD16 (sat_poolEq_proved (𝔸 := 𝔸))
    (.forkJoin P Q c r) hv hv' π

theorem proof_unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀ ε))
    (h' : CDerOn (specs 𝔸) (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  (proof_unit_forkJoin_std P Q c r
    (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h).1
    (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
      hR hR' h').1 π).2
    (CDerOn.unit_std hR hR' h' hπ)

theorem proof_ceqReg_acquire_release_le_std (v : Tm sigD16 .pure ξ.ctx (.base (thr 𝔸).lck))
    (r : CTm (thr 𝔸) Γ ξ k .reg) (hv : CValidReg L (.acquire v (.release v r)) P)
    (hv' : CValidReg L r P) :
    CEqReg (poolEq 𝔸) L (CTm.choice (.acquire v (.release v r)) r) r P :=
  ceqReg_poolEq_le_iff.2 ⟨hv, hv', poolLeAt_acquire_release v r hv hv'⟩

/-- The rule is not `eq-effect`. -/
local macro "ok" : term => `(by decide)

theorem proof_n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) := by
  unfold n1Ty n1L n1Pre
  lg_simp
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := half_pos') (hx' := half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [halfF_assn, Ref.star_emp]))
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := half_pos')
    (hx' := half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq ok μ
    (P := (Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn)
    (CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [Ref.obsA_erase_insert, Ref.star_emp, halfF_assn]
  lg_simp

theorem proof_n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax (fun _ => CRuleD16.NoEqEffect) (.reg μ n1Ty n1R n1Pre Fx.one) :=
  CDerOn.exit (fun _ h => h.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

theorem proof_n1L_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h => h.1 rfl)
    (fun h => h.2 rfl) (proof_n1L_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1R_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h => h.1 rfl)
    (fun h => h.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1Pre_sat (γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) :
    ((n1Pre (𝔸 := 𝔸)).sat γ).Nonempty := by
  unfold n1Pre
  rw [halfF_assn]
  exact ⟨(cellAt (1 / 2) half_pos' half_le_one false (.var .z) lockR.wk γ,
      Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
    (emp, Obs.obs ((1 : ℕ) : WithTop ℕ) ∅),
    (cellAt (1 / 2) half_pos' half_le_one false (.var .z) lockR.wk γ,
    Obs.none), ⟨rfl, rfl⟩, ⟨rfl, rfl, thr_precise _⟩,
    prod_join_iff.2 ⟨join_comm (join_emp _), Obs.join_none_right _⟩⟩

theorem proof_n1_le : CEqReg (poolEq 𝔸) n1Ty (CTm.choice n1L n1R) n1R n1Pre :=
  proof_ceqReg_acquire_release_le_std _ _ proof_n1L_valid proof_n1R_valid

theorem proof_n1_eff : CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  (Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (eff_actValid 𝔸)
    (fun h => h.1 rfl)
    (fun h => h.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).2

theorem proof_n1_unit (π : Pred) : CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre := by
  refine (CEqReg.unit_iff equivariantD16 noInventD16 Heap.w1 localActD16 proof_n1_le π).2 ?_
  cases π with
  | ro => exact CEffReg.unit proof_n1R_valid proof_n1_eff (π := .ro) trivial
  | det => exact CEffReg.unit proof_n1R_valid proof_n1_eff (π := .det) trivial
  | nb => exact CEffReg.unit_nb_of_ro proof_n1R_valid proof_n1_eff trivial

theorem proof_n1_not_effAt (π : Pred)
    (γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc]) (D : Finset 𝔸)
    (q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) :
    ¬ EffAt (effSem 𝔸) π n1Ty γ D ((CTm.choice (n1L (𝔸 := 𝔸)) n1R).den γ) q :=
  not_effAt_choice_acquire _ π _ _ _ γ D q

theorem proof_n1_not_eff {δ : Fx} {π : Pred} (hπ : δ.has π) :
    ¬ CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) (CTm.choice n1L n1R) n1Pre δ := fun h => by
  obtain ⟨ℓ⟩ : Nonempty 𝔸 := inferInstance
  let γ : (model 𝔸).env [Ty.base SBase.lck, Ty.base SBase.loc] := ((PUnit.unit, ℓ), ℓ)
  obtain ⟨q, hq⟩ := proof_n1Pre_sat γ
  exact proof_n1_not_effAt π γ (supp γ ∪ supp q.1) q
    (h π hπ γ q hq _ Finset.subset_union_left Finset.subset_union_right)

end

end SC.Std

end SSA.Designated
