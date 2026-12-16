module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.SafetyNode.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetyNode.lean
   Revision db2bf41d12833a510b8ee1587ae99ffde24d850b. See docs/ssa/ssa-v2/krishnaswami-op-specs.md. -/

public section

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

variable {R} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}

theorem ValidReg.proof_op {f : S.EOp} {sp : OpSpec T f} {fr : Prop} (ho : R.OpXAt sp fr)
    (a : sp.AnnIn Γ) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G) {F : CAssn T Γ}
    {F' : CAssn T (S.etrg f :: Γ)} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hside : ∀ γ, sp.side (a.at γ)) (hex : OpSpec.Exch a v.lg e F F')
    (hr : R.ValidReg L.wk r ((OpSpec.postAt a v.lg e).star F')) :
    R.ValidReg L (.op f v r) ((OpSpec.preAt a v.lg e).star F) := fun γ =>
  ho a v.lg e (hside γ) (r.funSupports_body γ) (fun x => hex (γ, x)) fun x _ => by
    have := hr (γ, x)
    rwa [at_wk_fun] at this

theorem ValidReg.proof_opFresh {f : S.EOp} {sp : OpSpec T f} {fr : Prop} (ho : R.OpXAt sp fr)
    (hf : fr) (a : sp.AnnIn Γ) (v : Tm S .pure ξ.ctx (S.esrc f)) (e : Tm S .pure Γ sp.G)
    {F : CAssn T Γ} {F' : CAssn T (S.etrg f :: Γ)} {r : CTm T (S.etrg f :: Γ) ξ.c l .reg}
    (hside : ∀ γ, sp.side (a.at γ)) (hex : OpSpec.Exch a v.lg e F F')
    (hr : R.ValidReg L.wk r (((OpSpec.postAt a v.lg e).star F').and Assn.fresh)) :
    R.ValidReg L (.op f v r) ((OpSpec.preAt a v.lg e).star F) := fun γ =>
  ho a v.lg e (hside γ) (r.funSupports_body γ) (fun x => hex (γ, x)) fun x hx ρ hρ D hD hK => by
    have := hr (γ, x) ρ ⟨hρ, hx hf⟩ D hD hK
    rwa [at_wk_fun] at this

end SafeRel

end Ref

end SSA.Specified
