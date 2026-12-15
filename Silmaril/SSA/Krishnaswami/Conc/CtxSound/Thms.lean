module

public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSemRen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong7.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolAdequacy.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Conc.CtxSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxSound.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Contextual equivalence for the contexts of the calculus (notes/concurrent/model.md 5.12, (P6))

A typed context keeps an equality of thread trees, and so two regions that are equal at a type
have the same `out` in every typed context that makes a program of them.

* `CCtxDer.sound_of`: **a typed context is a congruence of every equality of thread trees.**  If
  `r` and `r'` are related by `E` at the type of the hole, then `C[r]` and `C[r']` are related by `E`
  at the type of the context.  It is by the semantic congruences of `Conc/EqSem.lean` and
  `Conc/EqCong.lean`, one for each frame, and there is no derivation of an equation in it.  The
  subterms without the hole are to be valid, which is the hypothesis `hV`.  At the rule `∃` of a
  context the equality at the hole is weakened (`CEqReg.ren`): every equality of thread trees is
  kept by renaming, since the denotation of a renamed region is that at the renamed environment.
  `CCtxDer.sound`: when they are typed without the rules `eq-effect`, with no hypothesis.
  `CCtxDer.sound_cDer`: when they are typed with any rules, from an equality that satisfies the laws
  that are not laws of threads and keeps the predicates of effects.
* `CCtxDer.valid_plug`: a valid region in a typed context is valid.
* `PoolEqAt.out_eq`: two valid regions whose pools show the same have the same `out` from every
  state of the precondition, and it is not a fault.  It is `Pool.Equiv.out_closed`, (D13)(b).
* `CCtxDer.out_eq_of_poolEqAt`: **(P6) for the contexts of the calculus.**  Two valid regions whose
  pools show the same at the type of the hole have the same `out` in every typed context.
* `CCtxDer.out_eq_of_eq`: **contextual equivalence from a derivable equation**: by (T2) at the
  equality of pools, for the equation at the hole; then the context is a congruence of the equality
  of pools (`CCtxDer.sound_of`), its other subterms being valid by (T1); then (D13)(b).  The
  hypothesis is (D11) for pools: the equality of pools satisfies the laws.  No equation between
  `C[r]` and `C[r']` is derived, so the laws are not asked to be closed under substitution.

A closed program is a region in the empty context.  The theorems are for any context `Γ` and an
environment of it, and a closed program is the case of `Γ = []`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T}
  {Γ' : Ctx S} {l' : S.LTy} {L' : LTyR T.parts Γ' l'} {P' : CAssn T Γ'}

section Sound

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a) (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- A typed context is a congruence, with the equation at the hole last: the hole of a weakened
context is at the weakened type, and the equality is kept by renaming. -/
theorem CCtxDer.sound_aux {R : CRule → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (E : EqSem T) {J : CCtxJ T Γ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' l' .reg}, CEqReg E L' r r' P' → (J.eq r r').Holds E :=
  @CCtxDer.proof_sound_aux 𝔸 _ _ S W _ I T Sg 𝓔 Ax Γ' l' L' P' hE hI hW1 hL hSg R hV E J h

/-- **A typed context is a congruence of every equality of thread trees**, if its subterms
without the hole are valid. -/
theorem CCtxDer.sound_of {R : CRule → Prop} (hV : ∀ j, CDerOn Sg 𝓔 Ax R j → j.Safe)
    (E : EqSem T) {r r' : CTm T Γ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound_of hE hI hW1 hL hSg hV E he h

variable (hW2 : NomSepAlg.W2 𝔸 W)

include hW2

/-- A context whose subterms without the hole are typed without the rules `eq-effect` is a
congruence of every equality of thread trees. -/
theorem CCtxDer.sound {R : CRule → Prop} (hR : ¬ R .eqEffectReg) (hR' : ¬ R .eqEffectLab)
    (E : EqSem T) {r r' : CTm T Γ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.proof_sound hE hI hW1 hL hSg hW2 hR hR' E he h

/-- A context typed with any rules is a congruence of every equality of thread trees, if there
is an equality of thread trees that satisfies the laws that are not laws of threads and keeps the
predicates of effects. -/
theorem CCtxDer.sound_cDer (E₀ : EqSem T)
    (hLaw : E₀.Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax false)
    (hK : E₀.KeepsEff (EffSem.std hE hI hW1 hL)) {R : CRule → Prop} (E : EqSem T)
    {r r' : CTm T Γ' l' .reg} (he : CEqReg E L' r r' P') {J : CCtxJ T Γ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : (J.eq r r').Holds E :=
  CCtxDer.sound_of hE hI hW1 hL hSg
    (fun _ hj => (CDer.valid_std hE hI hW1 hW2 hL hSg E₀ hLaw hK hj.toCDer).1) E he h

/-- A valid region in a typed context is valid. -/
theorem CCtxDer.valid_plug {R : CRule → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {r : CTm T Γ' l' .reg} (hv : CValidReg L' r P') {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} {P : CAssn T Γ}
    (h : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) : CValidReg L (C.plug r) P :=
  CEqReg.left (E := EqSem.ofSafe T hE hW1)
    (CCtxDer.sound hE hI hW1 hL hSg hW2 hR hR' _ (CEqReg.refl hE hW1 hv) h)

end Sound

section Out

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

/-- **Two valid regions whose pools show the same have the same `out`**, and it is not a fault:
from each state `h · g` where `(h, ∅)` with a token is a part of the precondition at an environment
`γ`.  For a closed program `γ` is the environment of the empty context. -/
theorem PoolEqAt.out_eq {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
    {P : CAssn T Γ} (hv : CValidReg L r P) (hv' : CValidReg L r' P) (h : PoolEqAt r r' P)
    (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget (r.den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget (r'.den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget (r.den γ)))) w :=
  PoolEqAt.proof_out_eq hE hI hW1 hv hv' h γ hp hj

variable (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hW2 hL hSg

/-- **(P6) for the contexts of the calculus.**  Two valid regions whose pools show the same at
the type of the hole have the same `out` in every context that is typed without the rules
`eq-effect`, from each state of its precondition; and it is not a fault.  There is no derivation of
an equation here. -/
theorem CCtxDer.out_eq_of_poolEqAt {R : CRule → Prop} (hR : ¬ R .eqEffectReg)
    (hR' : ¬ R .eqEffectLab) {r r' : CTm T Γ' l' .reg} (hv : CValidReg L' r P')
    (hv' : CValidReg L' r' P') (he : PoolEqAt r r' P') {Γ : Ctx S} {l : S.LTy}
    {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} {P : CAssn T Γ}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_poolEqAt hE hI hW1 hW2 hL hSg hR hR' hv hv' he hC γ hp hj

/-- **Contextual equivalence from a derivable equation.**  If the equality of pools satisfies the
laws at the flag `b`, then an equation between `r` and `r'` with the flag `b`, derived with the
rules `R`, gives the same `out` of `C[r]` and `C[r']` for every context typed with the rules `R`,
from each state of its precondition; and it is not a fault.  If `R` has a rule `eq-effect` then
the equality of pools is to keep the predicates of effects. -/
theorem CCtxDer.out_eq_of_eq {Es : EffSem I} (hG : EffGens Es Sg 𝓔) {b : Bool}
    (hLaw : (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b) {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (EqSem.pool T hE hI hW1 hL).KeepsEff Es)
    {r r' : CTm T Γ' l' .reg} (he : CDerOn Sg 𝓔 Ax R (.eqReg b L' r r' P')) {Γ : Ctx S}
    {l : S.LTy} {L : LTyR T.parts Γ l} {C : CCtx T Γ' l' Γ l .reg} {P : CAssn T Γ}
    (hC : CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w :=
  CCtxDer.proof_out_eq_of_eq hE hI hW1 hW2 hL hSg hG hLaw hK he hC γ hp hj

end Out

end Ref

end SSA
