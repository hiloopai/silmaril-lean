module

public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiValidity.Conc.MetaSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSubst.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : Graded.CEffAlg T}

variable {Sg : SpecsD16 I} {Ax : CAx9BA T}

/-- (S3), in the form of the induction. -/
theorem Graded.CDerOn.substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Graded.CLaw.SubstClosed 𝓔 Ax) {j : Graded.CJudg T 𝓔}
    (h : Graded.CDerOn Sg 𝓔 Ax R j) : j.SubstOK Sg Ax R :=
  Graded.CDerOn.proof_substOK hq hq' hlaw h

/-- **(S3)**, for a set of rules that has the rule `conseq`: a judgement derivable with the rules,
of typing or of equality, is derivable with them after a substitution.  Where the set has a
congruence rule with a fresh name, it has the rule `conseq` of equality; where it has the rule
`law`, the laws are closed under substitution. -/
theorem Graded.CDerOn.subst {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → Graded.CLaw.SubstClosed 𝓔 Ax) {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : Graded.CDerOn Sg 𝓔 Ax R (j.subst σ) :=
  (h.substOK hq hq' hlaw).apply σ

/-- **(S3), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a substitution.  No
hypothesis on the laws: the derivation has no equation. -/
theorem Graded.CDerOn.subst_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : Graded.CJudg T 𝓔} (h : Graded.CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : Graded.CDerOn Sg 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun _ h => absurd h.2 (by decide))
    (fun _ h => absurd h.2 (by decide)) σ).mono fun _ _ h => h.1

/-- **(S3) Substitution of values.**  A derivable judgement, of typing or of equality, is derivable
after a substitution of pure values for its value variables, if the laws are closed under
substitution. -/
theorem Graded.CDer.subst (hlaw : Graded.CLaw.SubstClosed 𝓔 Ax) {j : Graded.CJudg T 𝓔} (h : Graded.CDer Sg 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : Graded.CDer Sg 𝓔 Ax (j.subst σ) :=
  (h.toOn.subst trivial (fun _ _ => trivial) (fun _ _ => hlaw) σ).toCDer

end Ref

end SSA
