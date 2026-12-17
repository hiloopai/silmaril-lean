module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseLab.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.EraseLayers.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.EraseSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseSound.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

section Trees

variable {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, Designated.ETm 𝒩 Γ L .reg →
  Designated.ETm 𝒩 Γ L .reg → Prop} {Γ : Ctx S} {l : S.LTy} {P : S.CTy}

/-- **(B3c)**: two erased terms that are equal in the erased equality have the same tree. -/
theorem _root_.SSA.Vff77e904.EEqv.den_eq (hAx : AxLab AxE) {e e' : Designated.ETm 𝒩 Γ l P}
    (h : Designated.EEqv AxE e e') : e.tree T = e'.tree T :=
  _root_.SSA.Vff77e904.EEqv.proof_den_eq hAx h

end Trees

variable {Sg : Specs I.toInterpretation} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {P : CAssn T Γ}
  {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, Designated.ETm 𝒩 Γ L .reg →
    Designated.ETm 𝒩 Γ L .reg → Prop}

/-- **The erased equality is a congruence for the contexts of the calculus.** -/
theorem CCtx.er_plug_eeqv {K : S.CTy} (C : CCtx T Γ' ξ' l' Γ ξ l K) {r r' : CTm T Γ' ξ' l' .reg}
    (h : Designated.EEqv AxE r.erased r'.erased) : Designated.EEqv AxE (C.plug r).erased (C.plug r').erased :=
  CCtx.proof_er_plug_eeqv C h

/-- Two regions whose erasures are equal in the erased equality have, in every context, erasures
with the same tree. -/
theorem CCtx.er_plug_den_eq (hAxE : AxLab AxE) (C : CCtx T Γ' ξ' l' Γ ξ l .reg)
    {r r' : CTm T Γ' ξ' l' .reg} (h : Designated.EEqv AxE r.erased r'.erased) :
    (C.plug r).erased.tree T = (C.plug r').erased.tree T :=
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
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg}
    (hv : CValidReg L' r P') (hv' : CValidReg L' r' P') (he : Designated.EEqv AxE r.erased r'.erased)
    {C : CCtx T Γ' ξ' l' Γ ξ l .reg} (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.proof_out_eq_of_er_eeqv hE hI hW1 hL hSg h𝓔 hAxE hA1 hR hR' hv hv' he hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hAx

/-- **(R1′), in a context typed with any rules**, if the two sides of each axiom of the calculus
are equal at the type when they are valid. -/
theorem CCtxDer.out_eq_of_er_eeqv_any (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : Designated.EEqv AxE r.erased r'.erased) {C : CCtx T Γ' ξ' l' Γ ξ l .reg}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  CCtxDer.proof_out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hA1 hv hv' he hC γ hp hj

/-- **(R1′)**: two valid regions whose erasures are equal in the erased equality are equal by the
contexts of the calculus. -/
theorem _root_.SSA.Vff77e904.SC.CtxEqAt.of_er_eeqv (h𝓔 : 𝓔.ActValid)
    (hAxE : AxLab AxE) {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') (hv' : CValidReg L' r' P')
    (he : Designated.EEqv AxE r.erased r'.erased) : SC.CtxEqAt Sg 𝓔 Ax R L' P' r r' := fun hC γ _ _ _ _ hp hj =>
  CCtxDer.out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hA1 hv hv' he hC γ hp hj

end Layers

end Ref

end SSA.Vff77e904
