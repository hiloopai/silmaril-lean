module

public import Silmaril.SSA.KrishnaswamiCAS.Conc.EraseSound.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.EraseLayers.Thms
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.EraseSound

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseSound.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T}
  {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy} {L' : LTyRD16 T.parts Γ' l'} {P' : CAssnD16 T Γ'}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ}
  {AxE : ∀ {Γ : Ctx S} {L : S.LTy}, ETm S T.tid T.lck Γ L .reg →
    ETm S T.tid T.lck Γ L .reg → Prop}

section Layers

variable [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
  (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
  (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f))

include hE hI hW1 hL hSg

/-- **(R1′), for two erasures equal in the erased equality**, in a context typed without the
rules `eq-effect`: two valid regions whose erasures are equal have the same `out` in every such
context, from each state of the precondition of the context; and neither faults. -/
theorem Graded.CCtxDer.out_eq_of_er_eeqv (h𝓔 : 𝓔.ActValid) (hAxE : AxLab T AxE) {R : Bool → CRuleD16 → Prop}
    (hR : ¬ R false .eqEffectReg) (hR' : ¬ R false .eqEffectLab) {r r' : CTm9BA T Γ' ξ' l' .reg}
    (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P') (he : EEqv AxE r.er r'.er)
    {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg} (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ)
    {h₀ g w : W} {o : Obs} (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ)
    (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Graded.CCtxDer.proof_out_eq_of_er_eeqv hE hI hW1 hL hSg h𝓔 hAxE hR hR' hv hv' he hC γ hp hj

variable
  (hAx : ∀ {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L : LTyRD16 T.parts Γ l} {s s' : CTm9BA T Γ ξ l .reg}
    {P : CAssnD16 T Γ}, Ax L s s' P → CValidReg9BA L s P → CValidReg9BA L s' P → TEqAt9BA L s s' P)

include hAx

/-- **(R1′), in a context typed with any rules**, if the two sides of each axiom of the calculus
are equal at the type when they are valid. -/
theorem Graded.CCtxDer.out_eq_of_er_eeqv_any (h𝓔 : 𝓔.ActValid) (hAxE : AxLab T AxE) {R : Bool → CRuleD16 → Prop}
    {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P')
    (he : EEqv AxE r.er r'.er) {C : CCtx9BA T Γ' ξ' l' Γ ξ l .reg}
    (hC : Graded.CCtxDer Sg 𝓔 Ax R L' P' (.reg L C P)) (γ : I.env Γ) {h₀ g w : W} {o : Obs}
    (hp : (((h₀, emp), o) : LPart 𝔸 W T.Fml) ∈ P.sat γ) (hj : Join h₀ g w) :
    I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r).den γ)))) w =
        I.Mt.withSched.out (run (St.init (Tree.forget ((C.plug r').den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r).den γ)))) w ∧
      ¬ I.Mt.withSched.Faults (run (St.init (Tree.forget ((C.plug r').den γ)))) w :=
  Graded.CCtxDer.proof_out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hv hv' he hC γ hp hj

/-- **(R1′)**: two valid regions whose erasures are equal in the erased equality are equal by the
contexts of the calculus. -/
theorem Graded.CtxEqAt.of_er_eeqv (h𝓔 : 𝓔.ActValid) (hAxE : AxLab T AxE) {R : Bool → CRuleD16 → Prop}
    {r r' : CTm9BA T Γ' ξ' l' .reg} (hv : CValidReg9BA L' r P') (hv' : CValidReg9BA L' r' P')
    (he : EEqv AxE r.er r'.er) : Graded.CtxEqAt Sg 𝓔 Ax R L' P' r r' := fun hC γ _ _ _ _ hp hj =>
  Graded.CCtxDer.out_eq_of_er_eeqv_any hE hI hW1 hL hSg hAx h𝓔 hAxE hv hv' he hC γ hp hj

end Layers

end Ref

end SSA
