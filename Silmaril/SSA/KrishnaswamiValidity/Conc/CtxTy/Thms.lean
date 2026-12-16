module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.CtxTy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.CtxTy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxTy.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

variable {T : ThrModelD16 I} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}

variable {Sg : SpecsD16 I} {𝓔 : Graded.CEffAlg T} {Ax : CAx9BA T} {L' : LTyRD16 T.parts Γ' l'}
  {P' : CAssnD16 T Γ'}

/-- More rules type more contexts. -/
theorem Graded.CCtxDer.mono {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c)
    {J : CCtxJ9BA T Γ' ξ' l'}
    (h : Graded.CCtxDer Sg 𝓔 Ax R L' P' J) : Graded.CCtxDer Sg 𝓔 Ax R₂ L' P' J :=
  Graded.CCtxDer.proof_mono hR h

/-- Congruence, with the equation at the hole last: the hole of a weakened context is at the
weakened type. -/
theorem Graded.CCtxDer.cong_aux {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax)
    {J : CCtxJ9BA T Γ' ξ' l'} (h : Graded.CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm9BA T Γ' ξ' l' .reg}, Graded.CDerOn Sg 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      Graded.CDerOn Sg 𝓔 Ax R₂ ((J.eq r r').judgGraded b) :=
  @Graded.CCtxDer.proof_cong_aux 𝔸 _ _ S W _ I T Γ' ξ' l' Sg 𝓔 Ax L' P' R R₂ hR b hEq hq hq' hlaw J h

/-- **Congruence.**  From an equation between `r` and `r'` at the type of the hole, and the typing
of the context, the equation between `C[r]` and `C[r']` at the type of the context.  The derivation
has the rules of equality at the flag `b` of the equation, by which the context is typed, and the
rules `R` of the typings of the other subterms: `R₂` is a set of rules with both.  For the rule
`∃` of a context the equation at the hole is weakened, by (S2): `R₂` has `conseq`, it has
`eq-conseq` where it has the congruence of a fresh action, and the laws are closed under
substitution. -/
theorem Graded.CCtxDer.cong {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax)
    {r r' : CTm9BA T Γ' ξ' l' .reg}
    (he : Graded.CDerOn Sg 𝓔 Ax R₂ (.eqReg b L' r r' P')) {J : CCtxJ9BA T Γ' ξ' l'}
    (h : Graded.CCtxDer Sg 𝓔 Ax R L' P' J) : Graded.CDerOn Sg 𝓔 Ax R₂ ((J.eq r r').judgGraded b) :=
  Graded.CCtxDer.cong_aux hR hEq hq hq' hlaw h he

/-- **Congruence, for all the rules**: a derivable equation at the type of the hole gives the
derivable equation between `C[r]` and `C[r']`, for a context typed with any rules. -/
theorem Graded.CCtxDer.cong_cDer (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} {b : Bool}
    {r r' : CTm9BA T Γ' ξ' l' .reg} (he : Graded.CEq Sg 𝓔 Ax b (.reg L' r r' P')) {J : CCtxJ9BA T Γ' ξ' l'}
    (h : Graded.CCtxDer Sg 𝓔 Ax R L' P' J) : Graded.CEq Sg 𝓔 Ax b (J.eq r r') :=
  (Graded.CCtxDer.cong (fun _ _ _ => trivial) (fun _ _ => trivial) trivial (fun _ _ => trivial) hlaw
    he.toOn h).toCDer

end Ref

end SSA
