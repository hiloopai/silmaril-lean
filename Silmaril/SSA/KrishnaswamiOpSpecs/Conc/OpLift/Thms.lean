module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.AssnLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/OpLift.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {f : S.EOp}

namespace Spec

variable (sp : Spec I f)

/-- At the lift, the frame is a rest of the exchange. -/
theorem _root_.SSA.Designated.Ref.Spec.lift_exch (a : (sp.lift T).AnnIn Γ) (v : Tm S .pure Γ (S.esrc f))
    (e : Tm S .pure Γ sp.G) (F : CAssn T Γ) : OpSpec.Exch a v e F F.wk :=
  (sp.lift_exch_iff a v e F F.wk).2 (Designated.Ref.entails_refl _)

variable {sp}

/-- At the lift, the postcondition beside the frame entails the postcondition beside the rest of
an exchange. -/
theorem _root_.SSA.Designated.Ref.Spec.lift_post_entails {a : (sp.lift T).AnnIn Γ} {v : Tm S .pure Γ (S.esrc f)}
    {e : Tm S .pure Γ sp.G} {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)}
    (h : OpSpec.Exch a v e F F') :
    ((liftA T (sp.postAt v e)).star F.wk).Entails ((OpSpec.postAt a v e).star F') :=
  Designated.Ref.star_mono (Designated.Ref.entails_refl (liftA T (sp.postAt v e))) ((sp.lift_exch_iff a v e F F').1 h)

/-- The same, with the hypothesis that the result is fresh. -/
theorem _root_.SSA.Designated.Ref.Spec.lift_post_entails_fresh {a : (sp.lift T).AnnIn Γ} {v : Tm S .pure Γ (S.esrc f)}
    {e : Tm S .pure Γ sp.G} {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)}
    (h : OpSpec.Exch a v e F F') :
    (((liftA T (sp.postAt v e)).star F.wk).and Assn.fresh).Entails
      (((OpSpec.postAt a v e).star F').and Assn.fresh) :=
  fun γ _ hp => ⟨Designated.Ref.Spec.lift_post_entails h γ hp.1, hp.2⟩

end Spec

/-- **op at the lift**, in the form of the sequential calculus: the specification of the action,
beside a frame. -/
theorem CDerOn.opL (hc : R false .op) (μ : Mode) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.reg μ L.wk r ((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg.lift 𝓔 Ax R (.reg μ L (.op f v r) ((liftA T ((Sg.sp f).preAt v.lg e)).star F)
      (𝓔.seq (𝓔.act f v.lg) ε)) :=
  CDerOn.op (Sg := Sg.lift) (F := F) (F' := F.wk) hc μ (Sg.sp f).liftAnn v e (fun _ => trivial)
      ((Sg.sp f).lift_exch _ _ _ _) h

/-- **op at the lift**, for an action whose result is fresh. -/
theorem CDerOn.opFreshL (hc : R false .opFresh) (μ : Mode) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    {ε : 𝓔.E Γ} (hf : Sg.fresh f)
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.reg μ L.wk r (((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk).and Assn.fresh)
        (𝓔.wk ε))) :
    CDerOn Sg.lift 𝓔 Ax R (.reg μ L (.op f v r) ((liftA T ((Sg.sp f).preAt v.lg e)).star F)
      (𝓔.seq (𝓔.act f v.lg) ε)) :=
  CDerOn.opFresh (Sg := Sg.lift) (F := F) (F' := F.wk) hc μ (Sg.sp f).liftAnn v e hf (fun _ =>
      trivial) ((Sg.sp f).lift_exch _ _ _ _) h

/-- **cong-op at the lift**. -/
theorem CDerOn.congOpL {b : Bool} (hc : R b .congOp) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L.wk r r' ((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk))) :
    CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L (.op f v r) (.op f v r') ((liftA T ((Sg.sp f).preAt v.lg e)).star F)) :=
  CDerOn.congOp (Sg := Sg.lift) (F := F) (F' := F.wk) hc (Sg.sp f).liftAnn v e (fun _ => trivial)
      ((Sg.sp f).lift_exch _ _ _ _) h

/-- **cong-op at the lift**, for an action whose result is fresh. -/
theorem CDerOn.congOpFreshL {b : Bool} (hc : R b .congOpFresh)
    (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hf : Sg.fresh f)
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L.wk r r' (((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk).and Assn.fresh))) :
    CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L (.op f v r) (.op f v r') ((liftA T ((Sg.sp f).preAt v.lg e)).star F)) :=
  CDerOn.congOpFresh (Sg := Sg.lift) (F := F) (F' := F.wk) hc (Sg.sp f).liftAnn v e hf (fun _ =>
      trivial) ((Sg.sp f).lift_exch _ _ _ _) h

end Ref

end SSA.Specified
