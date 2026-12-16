module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaSubst.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Conc.MetaSubst

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaSubst.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

/-- A substitution keeps the condition of the rule `fix-unif` for names: the names of the
environment after the substitution are among those of the environment before. -/
theorem CTm.KeepsNames.subst {Γ Δ : Ctx S} {ξ : Comp Γ} {m m' : S.LTy} {h : CTm T Γ ξ m' (.lab m)}
    {M : LTyR T.parts Γ m} (hk : h.KeepsNames M) {ζ : Comp Δ} (σ : MSubst ξ ζ) :
    (h.subst σ).KeepsNames (M.substS σ.all) :=
  CTm.KeepsNames.proof_subst hk σ

variable {Sg : Specs I} {Ax : CAx T}

/-- (S3), in the form of the induction. -/
theorem CDerOn.substOK {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔}
    (h : CDerOn Sg 𝓔 Ax R j) : j.SubstOK Sg Ax R :=
  CDerOn.proof_substOK hq hq' hlaw h

/-- **(S3)**, for a set of rules that has the rule `conseq`: a judgement derivable with the rules,
of typing or of equality, is derivable with them after a substitution.  Where the set has a
congruence rule with a fresh name, it has the rule `conseq` of equality; where it has the rule
`law`, the laws are closed under substitution. -/
theorem CDerOn.subst {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hq' : ∀ b, R b .congOpFresh → R b .eqConseq)
    (hlaw : ∀ b, R b .law → CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn Sg 𝓔 Ax R (j.subst σ) :=
  (h.substOK hq hq' hlaw).apply σ

/-- **(S3), for typing without `eq-effect`**: for a set of rules that has `conseq` and no rule
`eq-effect`, a typing derivable with the rules is derivable with them after a substitution.  No
hypothesis on the laws: the derivation has no equation. -/
theorem CDerOn.subst_typing {R : Bool → CRuleD16 → Prop} (hq : R false .conseq)
    (hE : ¬ R false .eqEffectReg)
    (hE' : ¬ R false .eqEffectLab) {j : CJudg T 𝓔} (h : CDerOn Sg 𝓔 Ax R j) (hj : j.IsTy)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDerOn Sg 𝓔 Ax R (j.subst σ) :=
  ((h.typing hE hE' hj).subst ⟨hq, rfl⟩ (fun _ h => absurd h.2 (by decide))
    (fun _ h => absurd h.2 (by decide)) σ).mono fun _ _ h => h.1

/-- **(S3) Substitution of values.**  A derivable judgement, of typing or of equality, is derivable
after a substitution of pure values for its value variables, if the laws are closed under
substitution. -/
theorem CDer.subst (hlaw : CLaw.SubstClosed 𝓔 Ax) {j : CJudg T 𝓔} (h : CDer Sg 𝓔 Ax j)
    {Δ : Ctx S} {ζ : Comp Δ} (σ : MSubst j.mark ζ) : CDer Sg 𝓔 Ax (j.subst σ) :=
  (h.toOn.subst trivial (fun _ _ => trivial) (fun _ _ => hlaw) σ).toCDer

end Ref

end SSA.Designated
