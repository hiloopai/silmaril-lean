module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

variable {𝓔 : CEffAlgRev T}

variable {Sg : Specs I} {Ax : CAx T}

/-- (S3), in the form of the induction. -/
theorem CDerOnRev.substOK {R : CRuleRev → Prop} (hq : R .conseq)
    (hq' : R .congOpFresh ∨ R .congNew → R .eqConseq)
    (hlaw : R .law → CLawRev.SubstClosed 𝓔 Ax) {j : CJudgRev T 𝓔}
    (h : CDerOnRev Sg 𝓔 Ax R j) : j.SubstOK Sg Ax R :=
  CDerOnRev.proof_substOK hq hq' hlaw h

/-- **(S3)**, for a set of rules that has the rule `conseq`: a judgement derivable with the rules,
of typing or of equality, is derivable with them after a substitution.  Where the set has a
congruence rule with a fresh name, it has the rule `conseq` of equality; where it has the rule
`law`, the laws are closed under substitution. -/
theorem CDerOnRev.subst {R : CRuleRev → Prop} (hq : R .conseq)
    (hq' : R .congOpFresh ∨ R .congNew → R .eqConseq)
    (hlaw : R .law → CLawRev.SubstClosed 𝓔 Ax) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOnRev Sg 𝓔 Ax R (j.subst σ) :=
  (h.substOK hq hq' hlaw).apply σ

/-- **(S3), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a substitution.  No
hypothesis on the laws: the derivation has no equation. -/
theorem CDerOnRev.subst_typing {R : CRuleRev → Prop} (hq : R .conseq) (hE : ¬ R .eqEffectReg)
    (hE' : ¬ R .eqEffectLab) {j : CJudgRev T 𝓔} (h : CDerOnRev Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOnRev Sg 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun h => absurd (h.elim (·.2) (·.2)) (by decide))
    (fun h => absurd h.2 (by decide)) σ).mono fun _ h => h.1

/-- **(S3) Substitution of values.**  A derivable judgement, of typing or of equality, is derivable
after a substitution of pure values for its value variables, if the laws are closed under
substitution. -/
theorem CDerRev.subst (hlaw : CLawRev.SubstClosed 𝓔 Ax) {j : CJudgRev T 𝓔} (h : CDerRev Sg 𝓔 Ax j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerRev Sg 𝓔 Ax (j.subst σ) :=
  (h.toOn.subst trivial (fun _ => trivial) (fun _ => hlaw) σ).toCDer

end Ref

end SSA
