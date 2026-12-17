module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.UnitPred.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/UnitPred.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Va743ddf4

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Va743ddf4.Ref
open _root_.SSA.Designated.SC.Std
open _root_.SSA.Vff77e904.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace SC.Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

theorem CDerOn.proof_unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  Vff77e904.Ref.CJudg.unit_of_valid
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h) hπ

theorem CDerOn.proof_unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  have hv := Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun b h => (hA1 b h).elim) hR hR' h
  CEffReg.unit_nb_of_ro hv.1 hv.2 hro

theorem CDerOn.proof_out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .ro)
    {γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (((∃ x : (Designated.SC.Std.model 𝔸).toInterpretation.lab k,
          (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
            (SSA.Std.modelD16 𝔸).Mt.withSched.out
              (run (St.init (Tree.forget (Tree.ret x : (thr 𝔸).Tr ((Designated.SC.Std.model 𝔸).toInterpretation.lab k))))) w) ∨
        (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          (SSA.Std.modelD16 𝔸).Mt.withSched.out
            (run (St.init (Tree.forget (⊥ : (thr 𝔸).Tr ((Designated.SC.Std.model 𝔸).toInterpretation.lab k))))) w) ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w) ∧
      ∃ O, (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
        O.Nonempty :=
  ⟨CUnitReg.out_ro SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
      (CDerOn.proof_unit_std hA1 hR hR' h hro) hp hj,
    CUnitReg.out_nb SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
      (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
        (fun b h => (hA1 b h).elim) hR hR' h).1
      (CDerOn.proof_unit_nb_of_ro_std hA1 hR hR' h hro) hp hj⟩

theorem CDerOn.proof_out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .nb)
    {γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CUnitReg.out_nb SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h).1
    (CDerOn.proof_unit_std hA1 hR hR' h hnb) hp hj

theorem proof_unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((Vff77e904.SC.Std.eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  (Vff77e904.SC.Std.unit_forkJoin_std P Q c r
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h).1
    (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
      (fun b h => (hA1 b h).elim) hR hR' h').1 π).2
    (CDerOn.proof_unit_std hA1 hR hR' h' hπ)

local macro "ok" : term => `(by decide)

theorem proof_n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) := by
  unfold n1Ty n1L n1Pre
  lg_simp
  refine CDerOn.conseq ok μ (CDerOn.acquire ok μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := ∅) (x := 1 / 2) (hx := SSA.Std.half_pos') (hx' := SSA.Std.half_le_one)
    (fun _ => ⟨WithTop.coe_lt_coe.2 Nat.zero_lt_one,
      fun _ h => absurd h (Finset.notMem_empty _)⟩) ?_)
    (entails_of_eq (by lg_simp; rw [halfF_assn, star_emp]))
  refine CDerOn.conseq ok μ (CDerOn.release ok μ (R := lockR.wk) (F := Assn.emp)
    (m := ((1 : ℕ) : WithTop ℕ)) (O := insert 0 ∅) (x := 1 / 2) (hx := SSA.Std.half_pos')
    (hx' := SSA.Std.half_le_one) (fun _ _ => thr_noHeld _) ?_)
    (entails_of_eq rfl)
  refine CDerOn.conseq ok μ
    (P := (Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ∅).star halfF.assn)
    (CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq)
    (entails_of_eq ?_)
  show ((Designated.Ref.obsA (thr 𝔸) _ ((1 : ℕ) : WithTop ℕ) ((insert 0 (∅ : Finset ℕ)).erase 0)).star
    _).star _ = _
  rw [obsA_erase_insert, star_emp, halfF_assn]
  lg_simp

theorem proof_n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1)
      (.reg μ n1Ty n1R n1Pre Fx.one) :=
  CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

theorem proof_n1L_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl)
    (fun _ h => h.1.2 rfl) (proof_n1L_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1R_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl)
    (fun _ h => h.1.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).1

theorem proof_n1_le :
    CEqReg (Designated.SC.EqSem.pool (thr 𝔸) SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16) n1Ty (CTm.choice n1L n1R)
      n1R n1Pre :=
  ceqReg_acquire_release_le SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 _ _ proof_n1L_valid proof_n1R_valid

theorem proof_n1_eff : CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  (Ref.CDerOn.valid_std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 specs_valid (eff_actValid 𝔸)
    (fun _ h => (h.2 rfl).elim) (fun _ h => h.1.1 rfl)
    (fun _ h => h.1.2 rfl) (proof_n1R_der (Ax := fun _ _ _ _ => False) .part)).2

theorem proof_n1_unit (π : Pred) : CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre := by
  refine (Designated.SC.CEqReg.unit_iff SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16 proof_n1_le π).2 ?_
  cases π with
  | ro => exact CEffReg.unit proof_n1R_valid proof_n1_eff (π := .ro) trivial
  | det => exact CEffReg.unit proof_n1R_valid proof_n1_eff (π := .det) trivial
  | nb => exact CEffReg.unit_nb_of_ro proof_n1R_valid proof_n1_eff trivial

end

end SC.Std

end SSA.Va743ddf4
