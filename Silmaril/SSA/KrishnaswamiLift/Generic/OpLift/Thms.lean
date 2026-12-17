module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/OpLift.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : Specs I} {Ax : CAx T}
  {R : Bool → CRuleD16 → Prop} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
  {f : S.EOp}

/-- **op at the lift**, in the form of the sequential calculus: the specification of the action,
beside a frame. -/
theorem CDerOn.opL (hc : R false .op) (μ : Mode) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.reg μ L.wk r ((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk) (𝓔.wk ε))) :
    CDerOn Sg.lift 𝓔 Ax R (.reg μ L (.op f v r) ((liftA T ((Sg.sp f).preAt v.lg e)).star F)
      (𝓔.seq (𝓔.act f v.lg) ε)) :=
  V60339516.Ref.CDerOn.op (𝒪 := Sg.lift) (F := F) (F' := F.wk) hc μ (Sg.sp f).liftAnn v e (fun _ => trivial)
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
  V60339516.Ref.CDerOn.opFresh (𝒪 := Sg.lift) (F := F) (F' := F.wk) hc μ (Sg.sp f).liftAnn v e hf (fun _ =>
      trivial) ((Sg.sp f).lift_exch _ _ _ _) h

/-- **cong-op at the lift**. -/
theorem CDerOn.congOpL {b : Bool} (hc : R b .congOp) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L.wk r r' ((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk))) :
    CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L (.op f v r) (.op f v r') ((liftA T ((Sg.sp f).preAt v.lg e)).star F)) :=
  V60339516.Ref.CDerOn.congOp (𝒪 := Sg.lift) (F := F) (F' := F.wk) hc (Sg.sp f).liftAnn v e (fun _ => trivial)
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
  V60339516.Ref.CDerOn.congOpFresh (𝒪 := Sg.lift) (F := F) (F' := F.wk) hc (Sg.sp f).liftAnn v e hf (fun _ =>
      trivial) ((Sg.sp f).lift_exch _ _ _ _) h

end SSA.V2cf150ea.Ref

namespace SSA.V60339516.Ref.CDerOn
export SSA.V2cf150ea.Ref.CDerOn (congOpFreshL congOpL opFreshL opL)
end SSA.V60339516.Ref.CDerOn
