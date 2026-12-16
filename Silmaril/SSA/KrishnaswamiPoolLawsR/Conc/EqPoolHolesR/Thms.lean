module

public import Silmaril.SSA.KrishnaswamiPoolContexts.Conc.EqPoolHolesR.Thms
public import Silmaril.SSA.KrishnaswamiPoolLawsR.Conc.Sound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqPoolHolesR.lean
   Revision 3548d4609196fb85f5663512b73679f7edd3fe5a. See docs/ssa/ssa-v2/krishnaswami-pool-laws-r.md. -/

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

variable {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ ξ l .reg}
  {P : CAssn T Γ}

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) (h𝓔 : 𝓔.ActValid)
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyR T.parts Γ l} {s s' : CTm T Γ ξ l .reg}
    {P : CAssn T Γ}, Ax L s s' P → CValidReg L s P → CValidReg L s' P → TEqAt L s s' P)

include hE hI hW1 hL hSg h𝓔 hAx

/-- **(T2) on runs, for regions, with the laws of threads.**  An equation of regions at the flag
`true` that is derived with the rules `R`: both sides are valid, and their pools are equal on runs
at each part of the precondition, under the hypotheses of `_root_.SSA.Lockset.Ref.CDerOn.sem_poolR`. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.poolEqAtR_thr {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    CValidReg L r P ∧ CValidReg L r' P ∧ PoolEqAtR r r' P :=
  (ceqReg_poolR_iff hE hI hW1 hL).1
    (_root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h)

/-- **(T3) for `out`, with the laws of threads, from the equality on runs.**  As `_root_.SSA.Lockset.Ref.CDerOn.ctxEq_thr`
(`SC/Conc/EqPoolHolesT3.lean`), with the hypotheses on the equality of pools on runs: an equation on
runs is one of the order of four clauses (`ceqReg_pool_of_poolR`), which is an equality by programs
with holes.  No action is asked not to block. -/
theorem _root_.SSA.Lockset.Ref.CDerOn.ctxEq_thrR [Nonempty T.Fml] {R : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSem.poolR T hE hI hW1 hL).Sat (EffSem.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSem.poolR T hE hI hW1 hL).DetSound (EffSem.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSem.poolR T hE hI hW1 hL).Unif)
    (h : _root_.SSA.Lockset.Ref.CDerOn Sg.lift 𝓔 Ax R (.eqReg true L r r' P)) :
    Pool.Fill.CtxEqRev I.Mt T.sem (regTy L P) ∅ (regFill r) (regFill r') :=
  CEqReg.ctxEq hE hI hW1 hL (ceqReg_pool_of_poolR hE hI hW1 hL
    (_root_.SSA.Lockset.Ref.CDerOn.eq_sound_poolR_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L r r' P) h))

end Ref

end SSA.Designated
