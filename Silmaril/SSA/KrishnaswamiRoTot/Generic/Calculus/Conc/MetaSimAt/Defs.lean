module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaFrame.Thms
public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaRewrite.Thms
public import Silmaril.SSA.KrishnaswamiPartialRo.Conc.MetaSimAt.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaSimAt.lean`
at `029ee33c7f2a022ced9aab709519aa7b191b8c63`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.V029ee33c

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩}

variable {𝓔 : CEffAlg T}

def CJudg.SimAtOK (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) : CJudg T 𝓔 → Prop
  | .reg (Γ := Γ) μ L r P ε => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (r' : CTm T Γ ξ' _ .reg),
      r.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) r' →
      CDerOn 𝒪 𝓔 Ax R (.reg μ (L.star F) r' (P.star F) ε)
  | .lab (Γ := Γ) μ L t M => ∀ (F : CAssn T Γ) (ξ' : Comp Γ) (t' : CTm T Γ ξ' _ (.lab _)),
      t.SimAt (fun γ : I.env Γ => (F.sat γ).Nonempty) t' →
      CDerOn 𝒪 𝓔 Ax R (.lab μ (L.star F) t' (M.star F))
  | .eqReg _ _ _ _ _ => True
  | .eqLab _ _ _ _ _ => True

end Ref

end SSA.V029ee33c
