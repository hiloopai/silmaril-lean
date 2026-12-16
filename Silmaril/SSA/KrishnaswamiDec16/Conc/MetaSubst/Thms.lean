module

public import Silmaril.SSA.KrishnaswamiDec16.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.MetaSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaSubst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I}

variable {𝓔 : CEffAlgD16 T}

/-- A substitution keeps the condition of the rule `fix-unif` for names: the names of the
environment after the substitution are among those of the environment before. -/
theorem CTmD16.KeepsNames.subst {Γ Δ : Ctx S} {m m' : S.LTy} {h : CTmD16 T Γ m' (.lab m)}
    {M : LTyRD16 T.parts Γ m} (hk : h.KeepsNames M) (σ : Subst Γ Δ) :
    (h.subst σ).KeepsNames (M.substS σ) :=
  CTmD16.KeepsNames.proof_subst hk σ

variable {Sg : SpecsD16 I} {Ax : CAxD16 T}

/-- (S3), in the form of the induction. -/
theorem CDerOnD16.substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLawD16.SubstClosed 𝓔 Ax) {j : CJudgD16 T 𝓔}
    (h : CDerOnD16 Sg 𝓔 Ax R j) : j.SubstOK Sg Ax R :=
  CDerOnD16.proof_substOK hq hq' hlaw h

/-- **(S3)**, for a set of rules that has the rule `conseq`: a judgement derivable with the rules,
of typing or of equality, is derivable with them after a substitution.  Where the set has a
congruence rule with a fresh name, it has the rule `conseq` of equality; where it has the rule
`law`, the laws are closed under substitution. -/
theorem CDerOnD16.subst {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLawD16.SubstClosed 𝓔 Ax) {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOnD16 Sg 𝓔 Ax R (j.subst σ) :=
  (h.substOK hq hq' hlaw).apply σ

/-- **(S3), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a substitution.  No
hypothesis on the laws: the derivation has no equation. -/
theorem CDerOnD16.subst_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudgD16 T 𝓔} (h : CDerOnD16 Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerOnD16 Sg 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun _ h => absurd h.2 (by decide))
    (fun _ h => absurd h.2 (by decide)) σ).mono fun _ _ h => h.1

/-- **(S3) Substitution of values.**  A derivable judgement, of typing or of equality, is derivable
after a substitution of pure values for its value variables, if the laws are closed under
substitution. -/
theorem CDerD16.subst (hlaw : CLawD16.SubstClosed 𝓔 Ax) {j : CJudgD16 T 𝓔} (h : CDerD16 Sg 𝓔 Ax j)
    {Δ : Ctx S} (σ : Subst j.ctx Δ) : CDerD16 Sg 𝓔 Ax (j.subst σ) :=
  (h.toOn.subst trivial (fun _ _ => trivial) (fun _ _ => hlaw) σ).toCDer

end Ref

end SSA
