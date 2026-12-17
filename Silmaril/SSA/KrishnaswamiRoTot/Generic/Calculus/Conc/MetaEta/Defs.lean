module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaSimAt.Thms
public import Silmaril.SSA.KrishnaswamiRunOrder.Conc.MetaEta.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaEta.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

/-- The rules of the formers of label terms. -/
def CRule.isLabFormer : CRule → Bool
  | .stoup | .fst | .snd | .pair | .top | .lam | .fix | .fixTotal | .sletLab => true
  | _ => false

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {𝓔 : CEffAlg T} {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}
  {Γ : Ctx S}
      {ξ : Comp Γ}

def LabBot (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRule → Prop) :
    {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P → Prop
  | Γ, _, l, .lab k, t => ∀ (μ : Mode) (L : LTyR T.parts Γ l) (M : LTyR T.parts Γ k), M.IsBot →
      CDerOn 𝒪 𝓔 Ax R (.lab μ L t M)
  | _, _, _, .reg, _ => True

def ArrEta (𝒪 : Specified.Ref.OpSpecs T) (𝓔 : CEffAlg T) (Ax : CAx T) (R : Bool → CRule → Prop) (μ : Mode)
    {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} (L : LTyR T.parts Γ l) :
    {k : S.LTy} → CTm T Γ ξ l (.lab k) → LTyR T.parts Γ k → Prop
  | _, .lam (A := A) r, .arr _ P φ => ∀ t : CTm T Γ ξ l (.lab (.arr A)),
      r = .app t.wk (.var .z) → CDerOn 𝒪 𝓔 Ax R (.lab μ L t (.arr A P φ))
  | _, _, _ => True

end Ref

end SSA.V029ee33c
