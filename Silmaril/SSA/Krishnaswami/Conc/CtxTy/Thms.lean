module

public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Conc.CtxTy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/CtxTy.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

variable {T : ThrModel I} {Γ' : Ctx S} {l' : S.LTy}

variable {Sg : Specs I} {𝓔 : CEffAlg T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

/-- More rules type more contexts. -/
theorem CCtxDer.mono {R R₂ : CRule → Prop} (hR : ∀ c, R c → R₂ c) {J : CCtxJ T Γ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : CCtxDer Sg 𝓔 Ax R₂ L' P' J :=
  CCtxDer.proof_mono hR h

/-- Congruence, with the equation at the hole last: the hole of a weakened context is at the
weakened type. -/
theorem CCtxDer.cong_aux {R R₂ : CRule → Prop} (hR : ∀ c, R c → R₂ c)
    (hEq : ∀ c, c.isEq = true → R₂ c) (hq : R₂ .conseq) (hlaw : CLaw.SubstClosed 𝓔 Ax)
    {b : Bool} {J : CCtxJ T Γ' l'} (h : CCtxDer Sg 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' l' .reg}, CDerOn Sg 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOn Sg 𝓔 Ax R₂ ((J.eq r r').judg b) :=
  @CCtxDer.proof_cong_aux 𝔸 _ _ S W _ I T Γ' l' Sg 𝓔 Ax L' P' R R₂ hR hEq hq hlaw b J h

/-- **Congruence.**  From an equation between `r` and `r'` at the type of the hole, and the typing
of the context, the equation between `C[r]` and `C[r']` at the type of the context.  The derivation
has the rules of equality, by which the context is typed, and the rules `R` of the typings of the
other subterms: `R₂` is a set of rules with both.  For the rule `∃` of a context the equation at
the hole is weakened, by (S2): `R₂` has `conseq`, and the laws are closed under substitution. -/
theorem CCtxDer.cong {R R₂ : CRule → Prop} (hR : ∀ c, R c → R₂ c)
    (hEq : ∀ c, c.isEq = true → R₂ c) (hq : R₂ .conseq) (hlaw : CLaw.SubstClosed 𝓔 Ax)
    {b : Bool} {r r' : CTm T Γ' l' .reg}
    (he : CDerOn Sg 𝓔 Ax R₂ (.eqReg b L' r r' P')) {J : CCtxJ T Γ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : CDerOn Sg 𝓔 Ax R₂ ((J.eq r r').judg b) :=
  CCtxDer.cong_aux hR hEq hq hlaw h he

/-- **Congruence, for all the rules**: a derivable equation at the type of the hole gives the
derivable equation between `C[r]` and `C[r']`, for a context typed with any rules. -/
theorem CCtxDer.cong_cDer (hlaw : CLaw.SubstClosed 𝓔 Ax) {R : CRule → Prop} {b : Bool}
    {r r' : CTm T Γ' l' .reg} (he : CEq Sg 𝓔 Ax b (.reg L' r r' P')) {J : CCtxJ T Γ' l'}
    (h : CCtxDer Sg 𝓔 Ax R L' P' J) : CEq Sg 𝓔 Ax b (J.eq r r') :=
  (CCtxDer.cong (fun _ _ => trivial) (fun _ _ => trivial) trivial hlaw he.toOn h).toCDer

end Ref

end SSA
