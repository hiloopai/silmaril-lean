module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.CtxSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/CtxSound.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Sg : Specs I.toInterpretation}
  {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- A typed context is a congruence, with the equation at the hole last: the hole of a weakened
context is at the weakened type, and the equality is kept by renaming. -/
theorem CCtxDer.sound_aux {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (E : EqSem T) {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CEqReg E L' r r' P' → (J.eq r r').Holds E :=
  @CCtxDer.proof_sound_aux 𝔸 _ _ S 𝒟 𝒩 W _ I T Sg 𝓔 Ax Γ' ξ' l' L' P' hE hI hW1 hL hSg R hV E J h

/-- **A typed context is a congruence of every equality of thread trees**, if its subterms
without the hole are valid. -/
theorem CCtxDer.sound_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound_of hE hI hW1 hL hSg hV E he h

/-- A context whose subterms without the hole are typed without the rules `eq-effect` is a
congruence of every equality of thread trees. -/
theorem CCtxDer.sound (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    (E : EqSem T) {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound hE hI hW1 hL hSg h𝓔 hR hR' E he h

/-- A context typed with any rules is a congruence of every equality of thread trees, if there
is an equality of thread trees that satisfies the laws that are not laws of threads, keeps the
predicates of effects, and has what `det` and `fix-unif` ask where the context is typed with
them. -/
theorem CCtxDer.sound_cDer (h𝓔 : 𝓔.ActValid) (E₀ : EqSem T)
    (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {R : Bool → CRuleD16 → Prop} (hDet : R false .det → E₀.DetSound (EffSem.std hE hI hW1 hL))
    (hU : R false .fixUnif → E₀.Unif) (hUN : R false .fixUnifN → E₀.UnifN) (E : EqSem T)
    {r r' : CTm T Γ' ξ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn.valid_of hE hI hW1 hL hSg (EffGens.std hE hI hW1 hL hSg 𝓔 h𝓔) E₀
      (fun _ => hLaw) (fun _ => hK) hDet hU hUN hj).1) E he h

/-- A valid region in a typed context is valid. -/
theorem CCtxDer.valid_plug (h𝓔 : 𝓔.ActValid) {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P') {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (h : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : CValidReg L (C.plug r) P :=
  CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound hE hI hW1 hL hSg h𝓔 hR hR' _ (CEqReg.refl hE hW1 hv) h)

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- **Two valid regions whose pools show the same have the same `out`**, and it is not a fault:
from each state `h · g` where `(h, ∅)` with a token is a part of the precondition at an environment
`γ`.  For a closed program `γ` is the environment of the empty context. -/
theorem _root_.SSA.Designated.SC.PoolEqAt.out_eq {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l}
    {r r' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ} (hv : CValidReg L r P) (hv' : CValidReg L r' P) (h : PoolEqAt r r' P)
    (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  _root_.SSA.Designated.SC.PoolEqAt.proof_out_eq hE hI hW1 hv hv' h γ hp hj

variable (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hL hSg

/-- **(P6) for the contexts of the calculus.**  Two valid regions whose pools show the same at
the type of the hole have the same `out` in every context that is typed without the rules
`eq-effect`, from each state of its precondition; and it is not a fault.  There is no derivation of
an equation here. -/
theorem CCtxDer.out_eq_of_poolEqAt (h𝓔 : 𝓔.ActValid)
    {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm T Γ' ξ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : PoolEqAt r r' P') {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyR T.parts Γ l} {C : CCtx T Γ' ξ' l' Γ ξ l .reg} {P : CAssn T Γ}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_poolEqAt hE hI hW1 hL hSg h𝓔 hR hR' hv hv' he hC γ hp hj

end Out

end Ref

end SSA.Designated
