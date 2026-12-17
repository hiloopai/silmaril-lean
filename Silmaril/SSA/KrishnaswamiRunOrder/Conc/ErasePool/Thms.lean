module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.ErasePool.Thms
public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.Embed.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.ErasePool

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ErasePool.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}

section Der

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **Erasure, for a typed region, without the rules `eq-effect`.**  A region typed in either
mode and its erasure have the same `out`, from each state of the precondition; and neither
faults. -/
theorem CDerOn.out_er_noEqEffect (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CDerOn.proof_out_er_noEqEffect hE hI hW1 hL hSg h𝓔 hR hR' h γ hp hj

/-- **Erasure by programs with holes.**  A valid region in a context of the calculus, typed
without the rules `eq-effect`, and the erasure of the whole have the same `out`, from each state
of the precondition of the context; and neither faults. -/
theorem CCtxDer.out_er_plug (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}
    {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'} {r : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init ((C.plug r).er.den T (I.cenv ξ γ)))) w :=
  CValidReg.out_er hE hW1 (CCtxDer.valid_plug hE hI hW1 hL hSg h𝓔 hR hR' hv hC) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **Erasure, for a typed region.**  A region typed with any rules, in either mode, and its
erasure have the same `out`, from each state `h · g` where `(h, ∅)` with a token is a part of the
precondition at `γ`; and neither faults.  The two sides of each axiom are to be equal at the type
when they are valid. -/
theorem CDerOn.out_er (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} {μ : Mode} {r : CTm T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : CDerOn Sg.lift 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w :=
  CDerOn.proof_out_er hE hI hW1 hL hSg hAx h𝓔 h γ hp hj

end Der

end Ref

end SSA.RunOrder
