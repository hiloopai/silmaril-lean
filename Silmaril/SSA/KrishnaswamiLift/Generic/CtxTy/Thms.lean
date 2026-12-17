module

public import Silmaril.SSA.KrishnaswamiLift.Generic.CtxTy.Defs
public import Silmaril.SSA.KrishnaswamiLift.Generic.Rules.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaRen.Thms
import Silmaril.Proofs.SSA.KrishnaswamiLift.Generic.CtxTy

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/CtxTy.lean
   Revision 2cf150eaba886f3be0bd3ebb420418dd3dac3aef. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.V2cf150ea.Ref

open Designated Designated.Ref Nom SepAlg
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Specified.Ref (OpSpecs)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}
variable {T : ThrModel I 𝒩} {Γ' : Ctx S} {ξ' : Comp Γ'} {l' : S.LTy}
variable {𝒪 : OpSpecs T} {𝓔 : CEffAlg T} {Ax : CAx T} {L' : LTyR T.parts Γ' l'}
  {P' : CAssn T Γ'}

/-- More rules type more contexts. -/
theorem CCtxDer.mono {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c)
    {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) : CCtxDer 𝒪 𝓔 Ax R₂ L' P' J := by
  induction h <;> (rule_by_tag SSA.V2cf150ea.Ref.CCtxDer <;>
    first | assumption | exact V60339516.Ref.CDerOn.mono hR ‹_›)

/-- Congruence, with the equation at the hole last: the hole of a weakened context is at the
weakened type. -/
theorem CCtxDer.cong_aux {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
    {J : CCtxJ T Γ' ξ' l'} (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) :
    ∀ {r r' : CTm T Γ' ξ' l' .reg}, CDerOn 𝒪 𝓔 Ax R₂ (.eqReg b L' r r' P') →
      CDerOn 𝒪 𝓔 Ax R₂ (Vff77e904.Ref.CEqJ.judg b (J.eq r r')) :=
  Proofs.CCtxDer.cong_aux hR hEq hq hq' hlaw h

/-- **Congruence.**  From an equation between `r` and `r'` at the type of the hole, and the typing
of the context, the equation between `C[r]` and `C[r']` at the type of the context.  The derivation
has the rules of equality at the flag `b` of the equation, by which the context is typed, and the
rules `R` of the typings of the other subterms: `R₂` is a set of rules with both.  For the rule
`∃` of a context the equation at the hole is weakened, by (S2): `R₂` has `conseq`, it has
`eq-conseq` where it has the congruence of a fresh action, and the laws are closed under
substitution. -/
theorem CCtxDer.cong {R R₂ : Bool → CRuleD16 → Prop} (hR : ∀ b c, R b c → R₂ b c) {b : Bool}
    (hEq : ∀ c, c.isEq = true → R₂ b c) (hq : R₂ false .conseq)
    (hq' : ∀ b, R₂ b .congOpFresh → R₂ b .eqConseq) (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax)
    {r r' : CTm T Γ' ξ' l' .reg}
    (he : CDerOn 𝒪 𝓔 Ax R₂ (.eqReg b L' r r' P')) {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) : CDerOn 𝒪 𝓔 Ax R₂ (Vff77e904.Ref.CEqJ.judg b (J.eq r r')) :=
  CCtxDer.cong_aux hR hEq hq hq' hlaw h he

/-- **Congruence, for all the rules**: a derivable equation at the type of the hole gives the
derivable equation between `C[r]` and `C[r']`, for a context typed with any rules. -/
theorem CCtxDer.cong_cDer (hlaw : Vff77e904.Ref.CLaw.SubstClosed 𝓔 Ax) {R : Bool → CRuleD16 → Prop} {b : Bool}
    {r r' : CTm T Γ' ξ' l' .reg} (he : CEq 𝒪 𝓔 Ax b (.reg L' r r' P')) {J : CCtxJ T Γ' ξ' l'}
    (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) : CEq 𝒪 𝓔 Ax b (J.eq r r') :=
  (CCtxDer.cong (fun _ _ _ => trivial) (fun _ _ => trivial) trivial (fun _ _ => trivial) hlaw
    he.toOn h).toCDer

/-! Silmaril compatibility with the preceding calculus. -/

variable {R : Bool → CRuleD16 → Prop} {J : CCtxJ T Γ' ξ' l'}

/-- Keep the same context, converting only its side typings. -/
theorem CCtxDer.toPrevious (h : CCtxDer 𝒪 𝓔 Ax R L' P' J) :
    Vff77e904.Ref.CCtxDer 𝒪 𝓔 Ax R L' P' J := by
  induction h <;> (rule_by_tag SSA.Vff77e904.Ref.CCtxDer <;>
    first | assumption | exact V60339516.Ref.CDerOn.toPrevious ‹_›)

/-- Reverse the conversion when no side typing can use the old read-only rule. -/
theorem CCtxDer.ofPrevious (off : ¬ R false .roInv)
    (h : Vff77e904.Ref.CCtxDer 𝒪 𝓔 Ax R L' P' J) :
    CCtxDer 𝒪 𝓔 Ax R L' P' J := by
  induction h <;> (rule_by_tag SSA.V2cf150ea.Ref.CCtxDer <;>
    first | assumption | exact V60339516.Ref.CDerOn.ofPrevious off ‹_›)

end SSA.V2cf150ea.Ref
