module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseSound.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.EraseSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseSound.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm 𝒩 Γ L .reg →
    ETm 𝒩 Γ L .reg → Prop}

/-- **The erased equality is a congruence for the contexts of the calculus.** -/
theorem CCtx.er_plug_eeqv {K : S.CTy} (C : CCtx T Γ' ξ' l' Γ ξ l K) {r r' : CTm T Γ' ξ' l' .reg}
    (h : EEqv AxE r.er r'.er) : EEqv AxE (C.plug r).er (C.plug r').er :=
  CCtx.proof_er_plug_eeqv C h

/-- Two regions whose erasures are equal in the erased equality have, in every context, erasures
with the same tree. -/
theorem CCtx.er_plug_den_eq (hAxE : AxLab AxE) (C : CCtx T Γ' ξ' l' Γ ξ l .reg)
    {r r' : CTm T Γ' ξ' l' .reg} (h : EEqv AxE r.er r'.er) :
    ETm.den T (C.plug r).er = ETm.den T (C.plug r').er :=
  CCtx.proof_er_plug_den_eq hAxE C h

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **(R1′), for two erasures equal in the erased equality**, in a context typed without the
rules `eq-effect`: two valid regions whose erasures are equal have the same `out` in every such
context, from each state of the precondition of the context; and neither faults. -/
theorem CCtxDer.out_eq_of_er_eeqv (h𝓔 : 𝓔.ActValid) (hAxE : AxLab AxE) {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : EEqv AxE r.er r'.er)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.proof_out_eq_of_er_eeqv hE hI hW1 hL hSg h𝓔 hAxE hR hR' hv hv' he hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **(R1′), in a context typed with any rules**, if the two sides of each axiom of the calculus
are equal at the type when they are valid. -/
theorem CCtxDer.out_eq_of_er_eeqv_any (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRuleD16 → Prop}
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : EEqv AxE r.er r'.er) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.proof_out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hv hv' he hC γ hp hj

/-- **(R1′)**: two valid regions whose erasures are equal in the erased equality are equal by the
contexts of the calculus. -/
theorem _root_.SSA.Designated.SC.CtxEqAt.of_er_eeqv (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRuleD16 → Prop}
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : EEqv AxE r.er r'.er) : CtxEqAt Sg 𝓔 Ax R L' P' r r' := fun hC γ _ _ _ _ hp hj =>
  CCtxDer.out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hv hv' he hC γ hp hj

end Layers

end Ref

end SSA.Designated
