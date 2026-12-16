module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode.Defs
import Silmaril.Proofs.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyNode.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

@[expose] public section

namespace SSA.Specified

open _root_.SSA.Designated _root_.SSA.Designated.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

namespace SafeRel

variable (R : Designated.Ref.SafeRel T)

/-! ## The rules of the nodes (safety.md 2.3) -/

variable {R} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

/-- op, in the form op-x -/
theorem ValidReg.op {f : S.EOp} {sp : OpSpec T f} {fr : Prop} (ho : R.OpXAt sp fr)
    (a : sp.AnnIn Γ) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {F' : CAssn T (S.etrg f :: Γ)} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hside : ∀ γ, sp.side (a.at γ)) (hex : OpSpec.Exch a v.lg e F F')
    (hr : R.ValidReg L.wk r ((OpSpec.postAt a v.lg e).star F')) :
    R.ValidReg L (.op f v r) ((OpSpec.preAt a v.lg e).star F) :=
  ValidReg.proof_op ho a v e hside hex hr

/-- op for an operation whose result is fresh. -/
theorem ValidReg.opFresh {f : S.EOp} {sp : OpSpec T f} {fr : Prop} (ho : R.OpXAt sp fr)
    (hf : fr) (a : sp.AnnIn Γ) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G)
    {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hside : ∀ γ, sp.side (a.at γ)) (hex : OpSpec.Exch a v.lg e F F')
    (hr : R.ValidReg L.wk r (((OpSpec.postAt a v.lg e).star F').and Assn.fresh)) :
    R.ValidReg L (.op f v r) ((OpSpec.preAt a v.lg e).star F) :=
  ValidReg.proof_opFresh ho hf a v e hside hex hr

end SafeRel

namespace Safety.Moded

variable {Sg : OpSpecs T} (𝒮 : Safety.Moded T Sg) {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy}
  {L : LTyR T.parts Γ l}

/-- forget-↓, for a region -/
theorem forgetReg {r : CTm T Γ ξ l .reg} {P : CAssn T Γ} (h : (𝒮.rel .tot).ValidReg L r P) :
    (𝒮.rel .part).ValidReg L r P := fun γ => 𝒮.forget (h γ)

/-- forget-↓, for a label term -/
theorem forgetLab {t : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (h : (𝒮.rel .tot).ValidLab L t M) : (𝒮.rel .part).ValidLab L t M :=
  fun γ e => 𝒮.forget (s := supp γ ∪ supp e) (h γ e)

end Safety.Moded

end Ref

end SSA.Specified
