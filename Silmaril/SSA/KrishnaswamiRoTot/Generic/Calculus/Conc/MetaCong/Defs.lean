module

public import Silmaril.SSA.KrishnaswamiRoTot.Generic.Calculus.Conc.MetaBetaLab.Thms
public import Silmaril.SSA.KrishnaswamiStep2.Conc.MetaCong.Thms

/-!
Neel Krishnaswami, *ssa-v2*, `lean/SSA/Generic/Calculus/Conc/MetaCong.lean`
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

variable {𝒪 : Specified.Ref.OpSpecs T} {Ax : CAx T}

def CJudg.Follows (𝒪 : Specified.Ref.OpSpecs T) (Ax : CAx T) (R : Bool → CRule → Prop) (b : Bool) (ν : Mode)
    (Rel : CTmRel T) :
    CJudg T 𝓔 → Prop
  | .reg μ L r P ε => Mode.Below ν μ → ∀ r', Rel _ _ _ _ r r' → CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqReg b L r r' P) ∧
      ∃ ε' : 𝓔.E _, CDerOn 𝒪 𝓔 Ax R (.reg ν L r' P ε') ∧ (𝓔.fx ε').le (𝓔.fx ε)
  | .lab μ L t M => Mode.Below ν μ → ∀ t', Rel _ _ _ _ t t' → CDerOn 𝒪 𝓔 Ax (CRule.WithEq R) (.eqLab b L t t' M) ∧
      CDerOn 𝒪 𝓔 Ax R (.lab ν L t' M)
  | _ => True

end Ref

end SSA.V029ee33c
