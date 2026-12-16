module

public import Silmaril.SSA.Refinement.Outer.Progress.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.LePool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EqTEqDetLe.Thms
import Silmaril.Proofs.SSA.Refinement.Outer.Designated

/-!
# Four-observation determinacy and five-observation runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC Nom SepAlg Refinement
open scoped Pointwise ProdAlg

namespace Ref.Guarded

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
  {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩}

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  (hl : ∀ a, I.mach.LocalAct a) (h0 : ∀ a w, I.Mt.step a w ≠ some ∅)
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy} {L Ln Lt Ld : LTyR T.parts Γ l}
  {r t : CTm T Γ ξ l .reg} {P : CAssn T Γ} {δ δ' : Fx}

include h0

/-- The original choice equation and the lower nonblocking effect give
the released equation and both directions at R0. -/
theorem det_pool_runs (low : CEffReg (EffSem.std he hi hw hl) Ln r P δ) (nb : δ.has .nb)
    (ht : CValidRegT Lt t P) (high : CEffReg (EffSem.std he hi hw hl) Ld t P δ') (dt : δ'.has .det)
    (eq : CEqReg (EqSem.pool T he hi hw hl) L (CTm.choice r t) t P) :
    CEqReg (EqSem.pool T he hi hw hl) L r t P ∧
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.EquivRet I.Mt T.sem D (r.den γ) (t.den γ) q.1 :=
  Proofs.det_pool_runs he hi hw hl h0 low nb ht high dt eq

/-- Discharge the original outer field on the released four-observation semantics. -/
theorem pool_detSound : (EqSem.pool T he hi hw hl).DetSound (EffSem.std he hi hw hl) :=
  fun _ low nb ht high dt _ eq => (det_pool_runs he hi hw hl h0 low nb ht high dt eq).1

end Ref.Guarded

end SSA.Designated
