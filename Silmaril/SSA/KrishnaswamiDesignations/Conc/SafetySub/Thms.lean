module

public import Silmaril.SSA.KrishnaswamiRunSafety.Conc.SafetySub.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Safety.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SafetySub.lean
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

namespace SafeRel

/-- **(sub)**: the order `le` of trees at a holding, knowing names, carries the relation down.  A
law that a relation may have. -/
def Sub (R : SafeRel T)
    (le : {l : S.LTy} → Finset 𝔸 → T.Tr (I.lab l) → T.Tr (I.lab l) → R.Rs → Prop) : Prop :=
  ∀ {l : S.LTy} {Post : PostL T l} {D : Finset 𝔸} {c c' : T.Tr (I.lab l)} {ρ : R.Rs},
    R.Kn D ρ → le D c c' ρ → R.safe Post D c' ρ → R.safe Post D c ρ

variable {R : SafeRel T}
  {le : {l : S.LTy} → Finset 𝔸 → T.Tr (I.lab l) → T.Tr (I.lab l) → R.Rs → Prop}
  {Γ : Ctx S} {ξ : Comp Γ} {l k : S.LTy} {L : LTyR T.parts Γ l}

/-- Subsumption, for a region: a region that is below a valid one, at each environment and each
known holding of the precondition, is valid. -/
theorem ValidReg.sub_le (hs : R.Sub le) {r r' : CTm T Γ ξ l .reg} {P : CAssn T Γ}
    (hle : ∀ (γ : I.env Γ) (ρ : R.Rs), R.er ρ ∈ P.sat γ → ∀ D : Finset 𝔸, supp γ ⊆ D →
      R.Kn D ρ → le D (r.den γ) (r'.den γ) ρ)
    (h : R.ValidReg L r' P) : R.ValidReg L r P :=
  fun γ ρ hρ D hD hK => hs hK (hle γ ρ hρ D hD hK) (h γ ρ hρ D hD hK)

/-- Subsumption, for a label term. -/
theorem ValidLab.sub_le (hs : R.Sub le) {t t' : CTm T Γ ξ l (.lab k)} {M : LTyR T.parts Γ k}
    (hle : ∀ (γ : I.env Γ) (e : I.lab k) (ρ : R.Rs), R.er ρ ∈ M.at γ e → ∀ D : Finset 𝔸,
      supp γ ∪ supp e ⊆ D → R.Kn D ρ → le D (t.den γ e) (t'.den γ e) ρ)
    (h : R.ValidLab L t' M) : R.ValidLab L t M :=
  fun γ e ρ hρ D hD hK => hs hK (hle γ e ρ hρ D hD hK) (h γ e ρ hρ D hD hK)

end SafeRel

end Ref

end SSA.Designated
