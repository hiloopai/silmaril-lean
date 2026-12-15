module

public import Silmaril.SSA.Krishnaswami.Conc.EqPoolHoles.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EqPoolHolesT3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A derivable equation is an equality by programs with holes (notes/concurrent/theorems.md (T3))

(T3) for the equality of pools `EqSem.pool` (`Thread/PoolLoopCong7.lean`).  It is (T2) (`Conc/EqSound.lean`)
and then (P6) for regions (`Conc/EqPoolHoles.lean`).  The hypotheses are those of (T2) at this instance:
the laws hold of pools, and, where a rule `eq-effect` is used, pools keep the predicates of effects.

* `CDerOn.ctxEq`: for an equation derived with a set of rules.
* `CEq.ctxEq`: for a derivable equation.

This file is the only one about programs with holes that mentions the judgement.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} [Nonempty T.Fml]

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {Es : EffSem I} {b : Bool}
  (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hW2 : NomSepAlg.W2 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (hG : EffGens Es Sg 𝓔)

include hE hI hW1 hW2 hL hSg hG

variable {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg} {P : CAssn T Γ}

/-- **(T3), for a set of rules.**  Let the laws at the flag `b` hold of the equality of pools, and, if
`R` has a rule `eq-effect`, let pools keep the predicates of effects.  Then an equation of regions
with the flag `b` that is derived with the rules of `R` is an equality by programs with holes. -/
theorem CDerOn.ctxEq (hLaw : (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b) {R : CRule → Prop}
    (hK : R .eqEffectReg ∨ R .eqEffectLab → (EqSem.pool T hE hI hW1 hL).KeepsEff Es)
    (h : CDerOn Sg 𝓔 Ax R (.eqReg b L r r' P)) :
    Pool.Fill.CtxEq I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CDerOn.eq_sound_of hE hI hW1 hW2 hL hSg hG _ hLaw hK (j := .reg L r r' P) h)

/-- **(T3).**  Let the laws hold of the equality of pools, and let pools keep the predicates of
effects.  Then a derivable equation of regions is an equality by programs with holes: `r ≅ r' : P`. -/
theorem CEq.ctxEq (hLaw : ∀ b, (EqSem.pool T hE hI hW1 hL).Sat Es 𝓔 Ax b)
    (hK : (EqSem.pool T hE hI hW1 hL).KeepsEff Es) (h : CEq Sg 𝓔 Ax b (.reg L r r' P)) :
    Pool.Fill.CtxEq I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL
    (CEq.sound hE hI hW1 hW2 hL hSg hG (fun _ => EqSem.pool T hE hI hW1 hL) hLaw hK h)

end Ref

end SSA
