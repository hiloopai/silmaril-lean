module

public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaThen.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStep2.Conc.MetaThen

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaThen.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {Γ : Ctx S} {ξ : Comp Γ}

variable {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

/-- The first half of what (S13) says of a judgement. -/
theorem CJudg.ThenOK.der {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔} (h : j.ThenOK 𝒪 Ax R) :
    CDerOn 𝒪 𝓔 Ax R j :=
  CJudg.ThenOK.proof_der h

local macro "ok " h:ident : term =>
  `((Or.inl ⟨$h, by decide, by decide⟩ : CRuleD16.NoThen _ _ _))

local macro "se" : term => `((Or.inr (Or.inl ⟨rfl, rfl⟩) : CRuleD16.NoThen _ false CRuleD16.subEffectReg))

/-- (S13), in the form of the induction. -/
theorem CDerOn.thenOK {R : Bool → CRuleD16 → Prop} {j : CJudg T 𝓔}
    (h : CDerOn 𝒪 𝓔 Ax R j) : j.ThenOK 𝒪 Ax (CRuleD16.NoThen R) :=
  CDerOn.proof_thenOK h

section Statements

variable {R : Bool → CRuleD16 → Prop}

/-- **(S13) `then` is admissible.**  A judgement derivable with the rules `R`, of typing or of
equality, is derivable with the rules of `R` other than `then`, and `sub-effect`; where `R` has
`eq-effect`, and the rules `eff` of equations. -/
theorem CDerOn.noThen {j : CJudg T 𝓔} (h : CDerOn 𝒪 𝓔 Ax R j) :
    CDerOn 𝒪 𝓔 Ax (CRuleD16.NoThen R) j :=
  h.thenOK.der

end Statements

end Ref

end SSA.Vff77e904
