module

public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxTy.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSemRen.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EqSound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffStd.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.CtxSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxSound.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- A typed context is a congruence, with the equation at the hole last: the hole of a weakened
context is at the weakened type, and the equality is kept by renaming. -/
theorem CCtxDerRev.sound_aux {R : CRuleRev → Prop} (hV : ∀ j, CDerOnRev Sg 𝓔 Ax R j → j.Safe)
    (E : EqSemRev T) {J : CCtxJ T Γ' l'} (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' l' .reg}, CEqRegRev E L' r r' P' → (J.eq r r').HoldsRev E :=
  @CCtxDerRev.proof_sound_aux 𝔸 _ _ S W _ I T Sg 𝓔 Ax Γ' l' L' P' hE hI hW1 hL hSg R hV E J h

/-- **A typed context is a congruence of every equality of thread trees**, if its subterms
without the hole are valid. -/
theorem CCtxDerRev.sound_of {R : CRuleRev → Prop} (hV : ∀ j, CDerOnRev Sg 𝓔 Ax R j → j.Safe)
    (E : EqSemRev T) {r r' : CTm T Γ' l' .reg} (he : CEqRegRev E L' r r' P') {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : (J.eq r r').HoldsRev E :=
  CCtxDerRev.proof_sound_of hE hI hW1 hL hSg hV E he h

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- A context whose subterms without the hole are typed without the rules `eq-effect` is a
congruence of every equality of thread trees. -/
theorem CCtxDerRev.sound {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    (E : EqSemRev T) {r r' : CTm T Γ' l' .reg} (he : CEqRegRev E L' r r' P') {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : (J.eq r r').HoldsRev E :=
  CCtxDerRev.proof_sound hE hI hW1 hL hSg hW2 hR hR' E he h

/-- A context typed with any rules is a congruence of every equality of thread trees, if there
is an equality of thread trees that satisfies the laws that are not laws of threads, keeps the
predicates of effects, and has what `det` and `fix-unif` ask where the context is typed with
them. -/
theorem CCtxDerRev.sound_cDer (E₀ : EqSemRev T)
    (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL))
    {R : CRuleRev → Prop} (hDet : R .det → E₀.DetSound (EffSem.std hE hI hW1 hL))
    (hU : R .fixUnif → E₀.Unif) (E : EqSemRev T)
    {r r' : CTm T Γ' l' .reg} (he : CEqRegRev E L' r r' P') {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : (J.eq r r').HoldsRev E :=
  CCtxDerRev.sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDerOnRev.valid_of hE hI hW1 hW2 hL hSg (EffGensRev.std hE hI hW1 hL hSg 𝓔) E₀
      (fun _ => hLaw) (fun _ => hK) hDet hU hj).1) E he h

/-- A valid region in a typed context is valid. -/
theorem CCtxDerRev.valid_plug {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {r : CTm T Γ' l' .reg} (hv : CValidRegRev L' r P') {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} {P : CAssn T Γ}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) : CValidRegRev L (C.plug r) P :=
  CEqRegRev.left (E := EqSemRev.ofSafe T hE hW1)
    (CCtxDerRev.sound hE hI hW1 hL hSg hW2 hR hR' _ (CEqRegRev.refl hE hW1 hv) h)

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- **Two valid regions whose pools show the same have the same `out`**, and it is not a fault:
from each state `h · g` where `(h, ∅)` with a token is a part of the precondition at an environment
`γ`.  For a closed program `γ` is the environment of the empty context. -/
theorem PoolEqAt.out_eqRev {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (hv : CValidRegRev L r P) (hv' : CValidRegRev L r' P) (h : PoolEqAt r r' P)
    (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  PoolEqAt.proof_out_eqRev hE hI hW1 hv hv' h γ hp hj

variable (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hW2 hL hSg

/-- **(P6) for the contexts of the calculus.**  Two valid regions whose pools show the same at
the type of the hole have the same `out` in every context that is typed without the rules
`eq-effect`, from each state of its precondition; and it is not a fault.  There is no derivation of
an equation here. -/
theorem CCtxDerRev.out_eq_of_poolEqAt {R : CRuleRev → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {r r' : CTm T Γ' l' .reg} (hv : CValidRegRev L' r P')
    (hv' : CValidRegRev L' r' P') (he : PoolEqAt r r' P') {Γ : Ctx S} {l : S.LTy}
    {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} {P : CAssn T Γ}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDerRev.proof_out_eq_of_poolEqAt hE hI hW1 hW2 hL hSg hR hR' hv hv' he hC γ hp hj

/-- **Contextual equivalence from a derivable equation.**  If the equality of pools satisfies the
laws at the flag `b`, then an equation between `r` and `r'` with the flag `b`, derived with the
rules `R`, gives the same `out` of `C[r]` and `C[r']` for every context typed with the rules `R`,
from each state of its precondition; and it is not a fault.  If `R` has a rule `eq-effect` then
the equality of pools is to keep the predicates of effects; if `R` has the rule `det`, or
`fix-unif`, the equality of pools is to have what the rule asks (`Conc/EqUnif.lean`). -/
theorem CCtxDerRev.out_eq_of_eq {Es : EffSem I} (hG : EffGensRev Es Sg 𝓔) {b : Bool}
    (hLaw : (EqSemRev.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b) {R : CRuleRev → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (EqSemRev.pool T hE hI hW1 hL).KeepsEff Es)
    (hDet : R .det → (EqSemRev.pool T hE hI hW1 hL).DetSound Es)
    (hU : R .fixUnif → (EqSemRev.pool T hE hI hW1 hL).Unif)
    {r r' : CTm T Γ' l' .reg} (he : CDerOnRev Sg 𝓔 Ax R (.eqReg b L' r r' P')) {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} {P : CAssn T Γ}
    (hC : CCtxDerRev Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDerRev.proof_out_eq_of_eq hE hI hW1 hW2 hL hSg hG hLaw hK hDet hU he hC γ hp hj

end Out

end Ref

end SSA
