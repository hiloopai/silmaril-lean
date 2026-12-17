module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms

/-!
[**Neel Krishnaswami**](../../../../../../NOTICES/KrishnaswamiSSA/README.md),
*ssa-v2*, `lean/SSA/SC/Std/UnitPred.lean` at
`029ee33c7f2a022ced9aab709519aa7b191b8c63`.
-/

public section

namespace SSA.V029ee33c.SC.Std

open Designated Designated.SC
open Designated.Ref hiding CJudg CEffAlg CLaw CDer CDerOn CStep CEq
open Designated.SC.Std hiding eff
open Vff77e904.SC.Std (eff)
open V029ee33c.Ref
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

theorem CDerOn.proof_unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  Vff77e904.Ref.CJudg.unit_of_valid
    (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h) hπ

theorem CDerOn.proof_unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  have hv := V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun b h => (hA1 b h).elim) hR hR' h
  CEffReg.unit_nb_of_ro hv.1 hv.2 hro

theorem CDerOn.proof_out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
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
      (CDerOn.proof_unit_std hA1 hR hR' h hro) hp hj,
    CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
      (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
        (fun b h => (hA1 b h).elim) hR hR' h).1
      (CDerOn.proof_unit_nb_of_ro_std hA1 hR hR' h hro) hp hj⟩

theorem CDerOn.proof_out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff 𝔸).fx ε).has .nb)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CUnitReg.out_nb equivariantD16 noInventD16 Heap.w1
    (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h).1
    (CDerOn.proof_unit_std hA1 hR hR' h hnb) hp hj

theorem proof_unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  (unit_forkJoin_std P Q c r
    (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h).1
    (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h').1 π).2
    (CDerOn.proof_unit_std hA1 hR hR' h' hπ)

theorem proof_n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) := by
  unfold n1Ty n1L n1Pre
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  refine CDerOn.conseq (by decide) μ (CDerOn.acquire (by decide) μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]; rw [halfF_assn, star_emp]; rfl))
  refine CDerOn.conseq (by decide) μ (CDerOn.release (by decide) μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos')
    (hx' := SSA.Std.half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq (by decide) μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn)
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, halfF_assn]
  dsimp only [Tm.lg, Tm.ren, SSA.Std.numT_ren, Comp.incl, Comp.all9BA, Ren.lift]
  rfl

theorem proof_n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1)
      (.reg μ n1Ty n1R n1Pre Fx.one) :=
  CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

theorem proof_n1L_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl)
    (fun _ h => h.1.2 rfl) (proof_n1L_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1R_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl)
    (fun _ h => h.1.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1_le :
    CEqReg (PoolOrders.SC.EqSem.poolS (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16) n1Ty (CTm.choice n1L n1R)
      n1R n1Pre :=
  ceqReg_acquire_release_le equivariantD16 noInventD16 Heap.w1 localActD16 _ _ proof_n1L_valid proof_n1R_valid

theorem proof_n1_eff : CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  (V029ee33c.Ref.CDerOn.valid_std equivariantD16 noInventD16 Heap.w1 localActD16 specs_valid (Vff77e904.SC.Std.eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl)
    (fun _ h => h.1.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).2

theorem proof_n1_unit (π : Pred) : CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre := by
  refine (Designated.SC.CEqReg.unit_iff equivariantD16 noInventD16 Heap.w1 localActD16 proof_n1_le π).2 ?_
  cases π with
  | ro => exact CEffReg.unit proof_n1R_valid proof_n1_eff (π := .ro) trivial
  | det => exact CEffReg.unit proof_n1R_valid proof_n1_eff (π := .det) trivial
  | nb => exact CEffReg.unit_nb_of_ro proof_n1R_valid proof_n1_eff trivial

end

end SSA.V029ee33c.SC.Std
