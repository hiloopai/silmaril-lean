module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiLift.Generic.CtxTy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.SC.Conc.CtxSound

/-!
**Neel Krishnaswami**, *ssa-v2*, `lean/SSA/SC/Conc/CtxSound.lean`
at `2cf150eaba886f3be0bd3ebb420418dd3dac3aef`. See `NOTICES/KrishnaswamiSSA`.

Silmaril replays his context induction on the revised side typings and
uses their inclusion into the preceding calculus for the corollaries.
-/

public section

namespace SSA.V2cf150ea

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- A typed context is a congruence, with the equation at the hole last: the hole of a weakened
context is at the weakened type, and the equality is kept by renaming. -/
theorem CCtxDer.sound_aux {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread)
    (E : EqSem T) {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CEqReg E L' r r' P' → (J.eq r r').Holds E :=
  Proofs.CCtxDer.sound_aux hE hI hW1 hL hSg hV E h

/-- **A typed context is a congruence of every equality of thread trees**, if its subterms
without the hole are valid. -/
theorem CCtxDer.sound_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg.lift 𝓔 Ax R j → j.SafeByThread)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.sound_aux hE hI hW1 hL hSg hV E h he

/-- A context whose subterms without the hole are typed without the rules `eq-effect` is a
congruence of every equality of thread trees. -/
theorem CCtxDer.sound (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  Vff77e904.Ref.CCtxDer.sound hE hI hW1 hL hSg h𝓔 hA1 hR hR' E he h.toPrevious

/-- A context typed with any rules is a congruence of every equality of thread trees, if there
is an equality of thread trees that satisfies the laws that are not laws of threads, keeps the
predicates of effects, and has what `det` and `fix-unif` ask where the context is typed with
them. -/
theorem CCtxDer.sound_cDer (h𝓔 : 𝓔.ActValid) (E₀ : EqSem T)
    (hLaw : Vff77e904.SC.EqSem.Sat E₀ (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hDet : R false .det → E₀.DetSound (EffSem.std hE hI hW1 hL))
    (hU : R false .fixUnif → E₀.Unif) (hUN : R false .fixUnifN → E₀.UnifN) (E : EqSem T)
    {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  Vff77e904.Ref.CCtxDer.sound_cDer hE hI hW1 hL hSg h𝓔 E₀ hLaw hK hA1 hDet hU hUN E he h.toPrevious

/-- A valid region in a typed context is valid. -/
theorem CCtxDer.valid_plug (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop}
    (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1) (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (h : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) : CValidReg L (C.plug r) P :=
  Vff77e904.Ref.CCtxDer.valid_plug hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv h.toPrevious

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

variable (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hL hSg

/-- **(P6) for the contexts of the calculus.**  Two valid regions whose pools show the same at
the type of the hole have the same `out` in every context that is typed without the rules
`eq-effect`, from each state of its precondition; and it is not a fault.  There is no derivation of
an equation here. -/
theorem CCtxDer.out_eq_of_poolEqAtS (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hA1 : ∀ b, R b .acquire1 → 𝓔.NoAcquire1)
    (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : Designated.SC.PoolEqAt r r' P') {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (hC : CCtxDer Sg.lift 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  Vff77e904.Ref.CCtxDer.out_eq_of_poolEqAtS hE hI hW1 hL hSg h𝓔 hA1 hR hR' hv hv' he hC.toPrevious γ hp hj

end Out

end Ref

end SSA.V2cf150ea
