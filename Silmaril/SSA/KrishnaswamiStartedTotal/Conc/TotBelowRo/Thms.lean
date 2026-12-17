module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotBelow.Thms
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolStartPart.Thms
public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelowRo.Thms
public import Silmaril.SSA.KrishnaswamiFrameRuns.Thread.PoolLeRFrameRuns.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Conc.TotBelowRo

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotBelowRo.lean` at `5f8fd950` and `99f14096`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

/-- Strengthen and frame the region given comparison with a return.
The intermediate signature requires a start at every precondition part. -/
theorem scTotCl_roInv_of_ends (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, SSA.NoLockset (L.at γ e))
    (hst : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸,
      Pool.HasStart I.sig (I.lab l) T.sem D q.1)
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      ∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotCl_roInv_of_ends hW1 hL hst hv hro φ

end SSA.V5f8fd950.Ref

namespace SSA.V99f14096.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref hiding scTotCl scTotCl_safe_validP scTotCl_sub_leRet scTot_validAt_cl
open _root_.SSA.V5f8fd950.Ref (scTotCl scTotCl_safe_validP scTotCl_sub_leRet scTot_validAt_cl)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}
  {L : LTyR T.parts Γ l} {r : CTm T Γ ξ l .reg} {P F F' : CAssn T Γ}

/-- Strengthen and frame the region given comparison with a return
only at parts with a start. -/
theorem scTotCl_roInv_of_ends (hW1 : NomSepAlg.W1 𝔸 W)
    (hL : ∀ γ e, SSA.NoLockset (L.at γ e))
    (hv : (scTotCl T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.HasStart I.sig (I.lab l) T.sem D q.1 →
      ∃ x : I.lab l, Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1)
    (φ : Fx) : (scTotCl T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scTotCl_roInv_of_ends hW1 hL hv hro φ

end SSA.V99f14096.Ref
