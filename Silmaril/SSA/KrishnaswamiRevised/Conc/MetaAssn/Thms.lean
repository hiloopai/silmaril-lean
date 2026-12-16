module

public import Silmaril.SSA.Krishnaswami.Conc.MetaAssn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Assn.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Valid.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.SafeDLaws.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Sound.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Conc.MetaAssn

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/MetaAssn.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S}

/-- Subtyping of label types is kept by a substitution: (E2). -/
theorem SubDRev.substS (σ : Subst Γ Δ) : {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M →
    SubDRev (L.substS σ) (M.substS σ) :=
  @SubDRev.proof_substS 𝔸 _ _ S W _ I Γ Δ σ

variable {T : ThrModel I}

@[csubst] theorem cellA_substSRev (q : ℚ) (hq : 0 < q) (hq' : q ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) (σ : Subst Γ Δ) :
    (cellARev q hq hq' s v R).substS σ = cellARev q hq hq' s (v.subst σ) (R.subst σ) :=
  proof_cellA_substSRev q hq hq' s v R σ

end Ref

end SSA
