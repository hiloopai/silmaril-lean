module

public import Silmaril.SSA.KrishnaswamiLift.Generic.AssnLaws.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.SafetySound.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Std.UnitPred.Thms
public import Silmaril.SSA.KrishnaswamiLift.SC.Std.Defs
import Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Std.UnitPred

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/UnitPred.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.SC.Std

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open _root_.SSA.Std (sigD16)
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.V60339516.Ref (CDerOn)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sigD16} {ξ : Comp Γ} {k : sigD16.LTy}
  {L : LTyR (thr 𝔸).parts Γ k} {r r' : CTm (thr 𝔸) Γ ξ k .reg} {P : CAssn (thr 𝔸) Γ}

theorem CDerOn.unit_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) {π : Pred}
    (hπ : ((eff 𝔸).fx ε).has π) : CUnitReg π r P :=
  Vff77e904.SC.Std.CDerOn.unit_std hA1 hR hR' h.toPrevious hπ

theorem CDerOn.unit_nb_of_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε))
    (hro : ((eff 𝔸).fx ε).has .ro) : CUnitReg .nb r P :=
  Vff77e904.SC.Std.CDerOn.unit_nb_of_ro_std hA1 hR hR' h.toPrevious hro

theorem CEq.unit_iff_std {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, ¬ R b .acquire1)
    (hDet : R true .det → (RunOrder.SC.Std.poolEq 𝔸).DetSound (effSem 𝔸)) (hU : R true .fixUnif → (RunOrder.SC.Std.poolEq 𝔸).Unif)
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) (ax 𝔸) R (.eqReg true L r r' P)) (π : Pred) :
    CUnitReg π r P ↔ CUnitReg π r' P :=
  Vff77e904.SC.Std.CEq.unit_iff_std hA1 hDet hU h.toPrevious π

theorem CDerOn.out_det_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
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
  Vff77e904.SC.Std.CDerOn.out_det_std hA1 hR hR' h.toPrevious hdet hp hj

theorem CDerOn.out_ro_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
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
  Vff77e904.SC.Std.CDerOn.out_ro_std hA1 hR hR' h.toPrevious hro hp hj

theorem CDerOn.out_ro_one_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hro : ((eff 𝔸).fx ε).has .ro)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    (∃ x : (model 𝔸).lab k,
        (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
          some {some (Res.mk ∅ (x, w))}) ∨
      (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some {none} :=
  Vff77e904.SC.Std.CDerOn.out_ro_one_std hA1 hR hR' h.toPrevious hro hp hj

theorem CDerOn.out_nb_std {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {ε : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L r P ε)) (hnb : ((eff 𝔸).fx ε).has .nb)
    {γ : (model 𝔸).env Γ} {h₀ g w : Heap 𝔸} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    ∃ O, (model 𝔸).Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w = some O ∧
      O.Nonempty :=
  Vff77e904.SC.Std.CDerOn.out_nb_std hA1 hR hR' h.toPrevious hnb hp hj

theorem unit_forkJoin_of_der {Ax : CAx (thr 𝔸)} {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, ¬ R b .acquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {P₀ : CAssn (thr 𝔸) Γ}
    (P Q : FmlIn (thr 𝔸) Γ) (c : CTm (thr 𝔸) Γ ξ (.arr .unit) .reg) (r : CTm (thr 𝔸) Γ ξ k .reg)
    {ε ε' : (eff 𝔸).E Γ}
    (h : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.fork P Q c (.join (.var .z) r.wk)) P₀
        ε))
    (h' : CDerOn (specs 𝔸).lift (eff 𝔸) Ax R (.reg .part L (.slet (.lam r.wk) c) P₀ ε'))
    {π : Pred} (hπ : ((eff 𝔸).fx ε').has π) :
    CUnitReg π (.fork P Q c (.join (.var .z) r.wk)) P₀ :=
  Vff77e904.SC.Std.unit_forkJoin_of_der hA1 hR hR' P Q c r h.toPrevious h'.toPrevious hπ

theorem n1L_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1)
      (.reg μ n1Ty n1L n1Pre (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
  Proofs.n1L_der μ

theorem n1R_der {Ax : CAx (thr 𝔸)} (μ : Mode) :
    CDerOn (specs 𝔸).lift (eff 𝔸) Ax (fun _ => Vff77e904.Ref.CRule.NoEqEffectA1)
      (.reg μ n1Ty n1R n1Pre Fx.one) :=
  V2cf150ea.Ref.CDerOn.exit (fun _ h => h.1.1) μ _ (Fx.le_refl _) fun _ _ hq => hq

end SSA.V2cf150ea.SC.Std
