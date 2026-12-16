module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.CtxTy.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.CtxTy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

variable {Sg : Specs I} {𝓔 : CEffAlgRev T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

/-- More rules type more contexts. -/
theorem CCtxDerRev.mono {R R₂ : CRuleRev → Prop} (hR : ∀ c, R c → R₂ c) {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : CCtxDerRev Sg 𝓔 Ax R₂ L' P' J :=
  CCtxDerRev.proof_mono hR h

/-- Congruence, with the equation at the hole last: the hole of a weakened context is at the
weakened type. -/
theorem CCtxDerRev.cong_aux {R R₂ : CRuleRev → Prop} (hR : ∀ c, R c → R₂ c)
    (hEq : ∀ c, c.isEq = true → R₂ c) (hq : R₂ .conseq) (hlaw : CLawRev.SubstClosed 𝓔 Ax)
    {b : Bool} {J : CCtxJ T Γ' l'} (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' l' .reg}, CDerOnRev Sg 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOnRev Sg 𝓔 Ax R₂ ((J.eq r r').judgRev b) :=
  @CCtxDerRev.proof_cong_aux 𝔸 _ _ S W _ I T Γ' l' Sg 𝓔 Ax L' P' R R₂ hR hEq hq hlaw b J h

/-- **Congruence.**  From an equation between `r` and `r'` at the type of the hole, and the typing
of the context, the equation between `C[r]` and `C[r']` at the type of the context.  The derivation
has the rules of equality, by which the context is typed, and the rules `R` of the typings of the
other subterms: `R₂` is a set of rules with both.  For the rule `∃` of a context the equation at
the hole is weakened, by (S2): `R₂` has `conseq`, and the laws are closed under substitution. -/
theorem CCtxDerRev.cong {R R₂ : CRuleRev → Prop} (hR : ∀ c, R c → R₂ c)
    (hEq : ∀ c, c.isEq = true → R₂ c) (hq : R₂ .conseq) (hlaw : CLawRev.SubstClosed 𝓔 Ax)
    {b : Bool} {r r' : CTm T Γ' l' .reg}
    (he : CDerOnRev Sg 𝓔 Ax R₂ (.eqReg b L' r r' P')) {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : CDerOnRev Sg 𝓔 Ax R₂ ((J.eq r r').judgRev b) :=
  CCtxDerRev.cong_aux hR hEq hq hlaw h he

/-- **Congruence, for all the rules**: a derivable equation at the type of the hole gives the
derivable equation between `C[r]` and `C[r']`, for a context typed with any rules. -/
theorem CCtxDerRev.cong_cDer (hlaw : CLawRev.SubstClosed 𝓔 Ax) {R : CRuleRev → Prop} {b : Bool}
    {r r' : CTm T Γ' l' .reg} (he : CEqRev Sg 𝓔 Ax b (.reg L' r r' P')) {J : CCtxJ T Γ' l'}
    (h : CCtxDerRev Sg 𝓔 Ax R L' P' J) : CEqRev Sg 𝓔 Ax b (J.eq r r') :=
  (CCtxDerRev.cong (fun _ _ => trivial) (fun _ _ => trivial) trivial hlaw he.toOn h).toCDer

end Ref

end SSA
