module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.CtxSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSemRen.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EqSound.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolLoopCong7.Thms
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.CtxSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxSound.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : CEffAlg9BA T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- A typed context is a congruence, with the equation at the hole last: the hole of a weakened
context is at the weakened type, and the equality is kept by renaming. -/
theorem CCtxDer9BA.sound_aux {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe)
    (E : EqSemD16 T) {J : CCtxJ9BA T Γ' ξ' l'} (h : CCtxDer9BA Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm9BA T Γ' ξ' l' .reg}, CEqReg9BA E L' r r' P' → (J.eq r r').Holds E :=
  @CCtxDer9BA.proof_sound_aux 𝔸 _ _ S W _ I T Sg 𝓔 Ax Γ' ξ' l' L' P' hE hI hW1 hL hSg R hV E J h

/-- **A typed context is a congruence of every equality of thread trees**, if its subterms
without the hole are valid. -/
theorem CCtxDer9BA.sound_of {R : Bool → CRuleD16 → Prop} (hV : ∀ j, CDerOn9BA Sg 𝓔 Ax R j → j.Safe)
    (E : EqSemD16 T) {r r' : CTm9BA T Γ' ξ' l' .reg} (he : CEqReg9BA E L' r r' P') {J : CCtxJ9BA T Γ' ξ' l'}
    (h : CCtxDer9BA Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer9BA.proof_sound_of hE hI hW1 hL hSg hV E he h

/-- A context whose subterms without the hole are typed without the rules `eq-effect` is a
congruence of every equality of thread trees. -/
theorem CCtxDer9BA.sound {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab)
    (E : EqSemD16 T) {r r' : CTm9BA T Γ' ξ' l' .reg} (he : CEqReg9BA E L' r r' P') {J : CCtxJ9BA T Γ' ξ' l'}
    (h : CCtxDer9BA Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer9BA.proof_sound hE hI hW1 hL hSg hR hR' E he h

/-- A context typed with any rules is a congruence of every equality of thread trees, if there
is an equality of thread trees that satisfies the laws that are not laws of threads, keeps the
predicates of effects, and has what `det` and `fix-unif` ask where the context is typed with
them. -/
theorem CCtxDer9BA.sound_cDer (E₀ : EqSemD16 T)
    (hLaw : E₀.Sat9BA (EffSemD16.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSemD16.std hE hI hW1 hL))
    {R : Bool → CRuleD16 → Prop} (hDet : R false .det → E₀.DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R false .fixUnif → E₀.Unif) (hUN : R false .fixUnifN → E₀.UnifN) (E : EqSemD16 T)
    {r r' : CTm9BA T Γ' ξ' l' .reg} (he : CEqReg9BA E L' r r' P') {J : CCtxJ9BA T Γ' ξ' l'}
    (h : CCtxDer9BA Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer9BA.sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOn9BA.valid_of hE hI hW1 hL hSg (EffGens9BA.std hE hI hW1 hL hSg 𝓔) E₀
      (fun _ => hLaw) (fun _ => hK) hDet hU hUN hj).1) E he h

/-- A valid region in a typed context is valid. -/
theorem CCtxDer9BA.valid_plug {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P') {Γ : Ctx S}
    {ξ : Comp Γ}
    {l : S.LTy} {L : LTyRD16 T.parts Γ l} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 T Γ}
    (h : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) : CValidReg9BA L (C.plug r) P :=
  CEqReg9BA.left (E := EqSemD16.ofSafe T hE hW1)
    (CCtxDer9BA.sound hE hI hW1 hL hSg hR hR' _ (CEqReg9BA.refl hE hW1 hv) h)

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- **Two valid regions whose pools show the same have the same `out`**, and it is not a fault:
from each state `h · g` where `(h, ∅)` with a token is a part of the precondition at an environment
`γ`.  For a closed program `γ` is the environment of the empty context. -/
theorem PoolEqAt9BA.out_eq {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l}
    {r r' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ} (hv : CValidReg9BA L r P) (hv' : CValidReg9BA L r' P) (h : PoolEqAt9BA r r' P)
    (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  PoolEqAt9BA.proof_out_eq hE hI hW1 hv hv' h γ hp hj

variable (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hL hSg

/-- **(P6) for the contexts of the calculus.**  Two valid regions whose pools show the same at
the type of the hole have the same `out` in every context that is typed without the rules
`eq-effect`, from each state of its precondition; and it is not a fault.  There is no derivation of
an equation here. -/
theorem CCtxDer9BA.out_eq_of_poolEqAt {R : Bool → CRuleD16 → Prop} (hR : ¬ R false .eqEffectReg)
    (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P')
    (hv' : CValidReg9BA L' r' P') (he : PoolEqAt9BA r r' P') {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
    {L : LTyRD16 T.parts Γ l} {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} {P : CAssnD16 T Γ}
    (hC : CCtxDer9BA Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer9BA.proof_out_eq_of_poolEqAt hE hI hW1 hL hSg hR hR' hv hv' he hC γ hp hj

end Out

end Ref

end SSA
