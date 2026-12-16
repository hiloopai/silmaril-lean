module

public import Silmaril.SSA.Krishnaswami9BA.Conc.ErasePool.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.Embed.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqCtx.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/ErasePool.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

section Der

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

theorem Graded.CDerOn.proof_out_er_noEqEffect (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {μ : Mode} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w := by
  have hs := (Graded.CDerOn.valid_std hE hI hW1 hL hSg h𝓔 hR hR' h).1
  cases μ with
  | part => exact CValidReg9BA.out_er hE hW1 hs γ hp hj
  | tot => exact CValidReg9BA.out_er hE hW1 (CValidRegT9BA.forget hs) γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

theorem Graded.CDerOn.proof_out_er (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} {μ : Mode} {r : CTm9BA T Γ ξ l .reg} {ε : 𝓔.E Γ}
    (h : Graded.CDerOn Sg 𝓔 Ax R (.reg μ L r P ε)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (r.er.den T (I.cenv ξ γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (r.er.den T (I.cenv ξ γ)))) w := by
  have hs := Graded.CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx h
  cases μ with
  | part => exact CValidReg9BA.out_er hE hW1 hs γ hp hj
  | tot => exact CValidReg9BA.out_er hE hW1 (CValidRegT9BA.forget hs) γ hp hj

end Der

end Ref

end SSA
