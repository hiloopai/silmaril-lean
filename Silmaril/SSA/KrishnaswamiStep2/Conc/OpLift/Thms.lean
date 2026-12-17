module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.OpLift.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.Rules.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/OpLift.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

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
  CDerOn.op (𝒪 := Sg.lift) (F := F) (F' := F.wk) hc μ (Sg.sp f).liftAnn v e (fun _ => trivial)
      ((Sg.sp f).lift_exch _ _ _ _) h

/-- **cong-op at the lift**. -/
theorem CDerOn.congOpL {b : Bool} (hc : R b .congOp) (v : Tm S .pure ξ.ctx (S.esrc f))
    (e : Tm S .pure Γ (Sg.sp f).G) {F : CAssn T Γ} {r r' : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (h : CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L.wk r r' ((liftA T ((Sg.sp f).postAt v.lg e)).star F.wk))) :
    CDerOn Sg.lift 𝓔 Ax R
      (.eqReg b L (.op f v r) (.op f v r') ((liftA T ((Sg.sp f).preAt v.lg e)).star F)) :=
  CDerOn.congOp (𝒪 := Sg.lift) (F := F) (F' := F.wk) hc (Sg.sp f).liftAnn v e (fun _ => trivial)
      ((Sg.sp f).lift_exch _ _ _ _) h

end Ref

end SSA.Vff77e904
