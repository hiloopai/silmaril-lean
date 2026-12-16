module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EqTEqCtx.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EqTEqSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EqTEqCtx.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}

section CtxExits

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

theorem Graded.CCtxDer.proof_out_eq_of_eq_thr (h𝓔 : 𝓔.ActValid) {R R' : Bool → CRuleD16 → Prop}
    (hLaw : R true .law → (EqSemD16.pool T hE hI hW1 hL).SatGraded (EffSemD16.std hE hI hW1 hL) 𝓔 Ax true)
    (hDet : R true .det → (EqSemD16.pool T hE hI hW1 hL).DetSound9BA (EffSemD16.std hE hI hW1 hL))
    (hU : R true .fixUnif → (EqSemD16.pool T hE hI hW1 hL).Unif) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R (.eqReg true L' r r' P')) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R' L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w := by
  have h : CEqReg9BA (EqSemD16.pool T hE hI hW1 hL) L (C.plug r) (C.plug r') P :=
    Graded.CCtxDer.sound_of hE hI hW1 hL hSg (fun _ hj => Graded.CDerOn.safe_any hE hI hW1 hL hSg h𝓔 hAx hj) _
      (Graded.CDerOn.eq_sound_pool_thr hE hI hW1 hL hSg h𝓔 hAx hLaw hDet hU (j := .reg L' r r' P') he)
      hC
  obtain ⟨h1, h2, h3⟩ := (ceqReg_pool_iff9BA hE hI hW1 hL).1 h
  exact PoolEqAt9BA.out_eq hE hI hW1 h1 h2 h3 γ hp hj

end CtxExits

end Ref

end SSA
