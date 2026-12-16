module

public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.CtxTy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRunOrder.Conc.CtxTy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxTy.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

variable {Sg : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

/-- More rules type more contexts. -/
theorem CCtxDer.mono {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c)
    {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : CCtxDer Sg 𝓔 Ax R₂ L' P' J :=
  CCtxDer.proof_mono hR h

/-- Congruence, with the equation at the hole last: the hole of a weakened context is at the
weakened type. -/
theorem CCtxDer.cong_aux {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : CLaw.SubstClosed 𝓔 Ax)
    {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CDerOn Sg 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOn Sg 𝓔 Ax R₂ ((J.eq r r').judg b) :=
  @CCtxDer.proof_cong_aux 𝔸 _ _ S 𝒟 𝒩 W _ I T Γ' ξ' l' Sg 𝓔 Ax L' P' R R₂ hR b hEq hq hq' hlaw J h

/-- **Congruence.**  From an equation between `r` and `r'` at the type of the hole, and the typing
of the context, the equation between `C[r]` and `C[r']` at the type of the context.  The derivation
has the rules of equality at the flag `b` of the equation, by which the context is typed, and the
rules `R` of the typings of the other subterms: `R₂` is a set of rules with both.  For the rule
`∃` of a context the equation at the hole is weakened, by (S2): `R₂` has `conseq`, it has
`eq-conseq` where it has the congruence of a fresh action, and the laws are closed under
substitution. -/
theorem CCtxDer.cong {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : CLaw.SubstClosed 𝓔 Ax)
    {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn Sg 𝓔 Ax R₂ (.eqReg b L' r r' P')) {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : CDerOn Sg 𝓔 Ax R₂ ((J.eq r r').judg b) :=
  CCtxDer.cong_aux hR hEq hq hq' hlaw h he

/-- **Congruence, for all the rules**: a derivable equation at the type of the hole gives the
derivable equation between `C[r]` and `C[r']`, for a context typed with any rules. -/
theorem CCtxDer.cong_cDer (hlaw : CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} {b : Bool}
    {r r' : CTm T Γ' ξ' l' .reg} (he : CEq Sg 𝓔 Ax b (.reg L' r r' P')) {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : CEq Sg 𝓔 Ax b (J.eq r r') :=
  (CCtxDer.cong (fun _ _ _ => trivial) (fun _ _ => trivial) trivial (fun _ _ => trivial) hlaw
    he.toOn h).toCDer

end Ref

end SSA.RunOrder
