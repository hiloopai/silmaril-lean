module

public import Silmaril.SSA.Krishnaswami9BA.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaEtaLab.Thms
public import Silmaril.SSA.KrishnaswamiValidity.Conc.MetaSimAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEta.lean
   Revision 6e048a653d77c3682827cb4f9676d39c2986063a. See docs/ssa/ssa-v2/krishnaswami-validity.md. -/

@[expose] public section

noncomputable section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {𝓔 : Graded.CEffAlg T} {Sg : SpecsD16 I} {Ax : CAx9BA T} {Γ : Ctx S}
      {ξ : Comp Γ}

/-- What the lemma below says of a term: a label term has every type that cannot be entered. -/
def Graded.LabBot (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm9BA T Γ ξ l P → Prop
  | Γ, _, l, .lab k, t => ∀ (μ : Mode) (L : LTyRD16 T.parts Γ l) (M : LTyRD16 T.parts Γ k), M.IsBot →
      Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t M)
  | _, _, _, .reg, _ => True

/-! ### ⇒-η -/

/-- What ⇒-η says of a label term and a type, from left to right. -/
def Graded.ArrEta (Sg : SpecsD16 I) (𝓔 : Graded.CEffAlg T) (Ax : CAx9BA T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyRD16 T.parts Γ l) :
    {k : S.LTy} → CTm9BA T Γ ξ l (.lab k) → LTyRD16 T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTm9BA T Γ ξ l (.lab (.arr A)),
      r = .app t.wk (.var .z) → Graded.CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA
