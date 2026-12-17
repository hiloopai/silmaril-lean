module

public import Silmaril.SSA.KrishnaswamiStageOps.Conc.MetaEta.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaEtaLab.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaSimAt.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/MetaEta.lean
   Revision aec6fb553e800aebde68380dab7b86ef6da49fba. See docs/ssa/ssa-v2/krishnaswami-run-order.md. -/

@[expose] public section

namespace SSA.RunOrder

open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Specified.Ref (OpSpecs)

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {Sg : OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

/-- What the lemma below says of a term: a label term has every type that cannot be entered. -/
def LabBot (Sg : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P → Prop
  | Γ, _, l, .lab k, t => ∀ (μ : Mode) (L : LTyR T.parts Γ l) (M : LTyR T.parts Γ k), M.IsBot →
      CDerOn Sg 𝓔 Ax R (.lab μ L t M)
  | _, _, _, .reg, _ => True

/-! ### ⇒-η -/

/-- What ⇒-η says of a label term and a type, from left to right. -/
def ArrEta (Sg : OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRuleD16 → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTm T Γ ξ l (.lab (.arr A)),
      r = .app t.wk (.var .z) → CDerOn Sg 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA.RunOrder
