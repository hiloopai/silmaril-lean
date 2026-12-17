module

public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.ExampleLock.Thms
public import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.LePool.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.UnitPred.Thms
import Silmaril.Proofs.SSA.KrishnaswamiEqEffect.SC.Std.UnitPred

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/SC/Std/UnitPred.lean`
at `a743ddf418004dd17b504a146be59e99a84b64d5`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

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

theorem CDerOn.unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  CDerOn.proof_unit_std hA1 hR hR' h hπ

theorem CDerOn.unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  CDerOn.proof_unit_nb_of_ro_std hA1 hR hR' h hro

theorem CEq.unit_iff_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtS_std_seg (hEE := hEE) hA1 hDet hU h
  exact Designated.SC.PoolEqAt.unit_iff hv hv' hp π

theorem CDerOn.out_det_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) (hdet : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .det)
    {γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree (SSA.Std.modelD16 𝔸).sig.R ((Designated.SC.Std.model 𝔸).toInterpretation.lab k),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      (SSA.Std.modelD16 𝔸).Mt.psiDet ((Designated.SC.Std.model 𝔸).toInterpretation.lab k) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        (SSA.Std.modelD16 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget (Tree.thrF c₀ : (thr 𝔸).Tr ((Designated.SC.Std.model 𝔸).toInterpretation.lab k))))) w ∧
      ¬ (SSA.Std.modelD16 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  CUnitReg.out_det SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    (CDerOn.unit_std hA1 hR hR' h hdet) hp hj

theorem CDerOn.out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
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
  CDerOn.proof_out_ro_std hA1 hR hR' h hro hp hj

theorem CDerOn.out_ro_one_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .ro)
    {γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (Designated.SC.Std.model 𝔸).toInterpretation.lab k,
        (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  CUnitReg.out_ro_one SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 (CDerOn.unit_std hA1 hR hR' h hro) hp hj

theorem CDerOn.out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((Vff77e904.SC.Std.eff 𝔸).fx ε).has .nb)
    {γ : (Designated.SC.Std.model 𝔸).toInterpretation.env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (SSA.Std.modelD16 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CDerOn.proof_out_nb_std hA1 hR hR' h hnb hp hj

theorem unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (Vff77e904.SC.Std.eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((Vff77e904.SC.Std.eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  proof_unit_forkJoin_of_der hA1 hR hR' P Q c r h h' hπ

local macro "ok" : term => `(by decide)

theorem n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  proof_n1L_der μ

theorem n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (Vff77e904.SC.Std.eff 𝔸) Ax (fun _ => Ref.CRuleD16.NoEqEffectA1)
      (.reg μ n1Ty n1R n1Pre Fx.one) :=
  proof_n1R_der μ

theorem n1L_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  proof_n1L_valid

theorem n1R_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  proof_n1R_valid

theorem n1_le :
    CEqReg (Designated.SC.EqSem.pool (thr 𝔸) SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16) n1Ty (CTm.choice n1L n1R)
      n1R n1Pre :=
  proof_n1_le

theorem n1_eff : CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  proof_n1_eff

theorem n1_unit (π : Pred) : CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre :=
  proof_n1_unit π

end

end SC.Std

end SSA.Va743ddf4
