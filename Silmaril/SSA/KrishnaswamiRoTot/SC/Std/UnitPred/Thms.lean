module

public import Silmaril.SSA.KrishnaswamiLift.SC.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRules.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqPoolThr.Thms
public import Silmaril.SSA.KrishnaswamiPoolOrders.Compatibility.Orders.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRoTot.SC.Std.UnitPred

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

theorem CDerOn.unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  CDerOn.proof_unit_std hA1 hR hR' h hπ

theorem CDerOn.unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  CDerOn.proof_unit_nb_of_ro_std hA1 hR hR' h hro

theorem CEq.unit_iff_std {R : Bool → CRule → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hEE : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸))
    (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P := by
  obtain ⟨hv, hv', hp⟩ := CEq.poolEqAtS_std_seg (hEE := hEE) hA1 hDet hU h
  exact Designated.SC.PoolEqAt.unit_iff hv hv' hp π

theorem CDerOn.out_det_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hdet : ((eff 𝔸).fx ε).has .det)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ c₀ : Tree (model 𝔸).sig.R ((model 𝔸).lab k),
      Supports (↑(supp (𝔸 := 𝔸) γ ∪ supp h₀ ∪ supp g) : Set 𝔸) c₀ ∧
      (model 𝔸).Mt.psiDet ((model 𝔸).lab k) (supp γ ∪ supp h₀ ∪ supp g) c₀ h₀ ∧
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        (model 𝔸).Mt.withSched.out
          (run (St.init (Tree.forget (Tree.thrF c₀ : (thr 𝔸).Tr ((model 𝔸).lab k))))) w ∧
      ¬ (model 𝔸).Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  CUnitReg.out_det equivariantD16 noInventD16 Heap.w1
    (CDerOn.unit_std hA1 hR hR' h hdet) hp hj

theorem CDerOn.out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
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
  CDerOn.proof_out_ro_std hA1 hR hR' h hro hp hj

theorem CDerOn.out_ro_one_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (model 𝔸).lab k,
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  CUnitReg.out_ro_one equivariantD16 noInventD16 Heap.w1 (CDerOn.unit_std hA1 hR hR' h hro) hp hj

theorem CDerOn.out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff 𝔸).fx ε).has .nb)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  CDerOn.proof_out_nb_std hA1 hR hR' h hnb hp hj

theorem unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRule → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ∀ b, ¬ R b .eqEffectReg) (hR' : ∀ b, ¬ R b .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  proof_unit_forkJoin_of_der hA1 hR hR' P Q c r h h' hπ

theorem n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  proof_n1L_der μ

theorem n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => CRule.NoEqEffectA1)
      (.reg μ n1Ty n1R n1Pre Fx.one) :=
  proof_n1R_der μ

theorem n1L_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1L n1Pre :=
  proof_n1L_valid

theorem n1R_valid : CValidReg (n1Ty (𝔸 := 𝔸)) n1R n1Pre :=
  proof_n1R_valid

theorem n1_le :
    CEqReg (PoolOrders.SC.EqSem.poolS (thr 𝔸) equivariantD16 noInventD16 Heap.w1 localActD16) n1Ty (CTm.choice n1L n1R)
      n1R n1Pre :=
  proof_n1_le

theorem n1_eff : CEffReg (effSem 𝔸) (n1Ty (𝔸 := 𝔸)) n1R n1Pre Fx.one :=
  proof_n1_eff

theorem n1_unit (π : Pred) : CUnitReg π (CTm.choice (n1L (𝔸 := 𝔸)) n1R) n1Pre :=
  proof_n1_unit π

end

end SSA.V029ee33c.SC.Std
