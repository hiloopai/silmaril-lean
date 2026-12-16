module

public import Silmaril.SSA.Krishnaswami.Std.Assn.Thms
import Silmaril.Proofs.SSA.ParallelAudit.Shares

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-threads.md` §2.1.
Adapted from his proof of `Std.cellA_split` in `lean/SSA/Std/Assn.lean`.
See NOTICES/KrishnaswamiSSA for provenance and terms. -/

public section

namespace SSA.Std

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : Ref.ThrModel I} {Γ : Ctx S}

/-- Split a held cell into a held share and a plain share of the same lock.
Taking both fractions equal gives the half-share identity. -/
theorem heldA_split {q q' r : ℚ} (hq : 0 < q) (hq' : 0 < q') (hr : r ≤ 1) (e : r = q + q')
    (v : Tm S .pure Γ (.base T.lck)) (R : FmlIn T Γ) :
    heldA r (e ▸ add_pos hq hq') hr v R =
      (heldA q hq (le_trans (le_add_of_nonneg_right hq'.le) (e ▸ hr)) v R).star
        (lockA q' hq' (le_trans (le_add_of_nonneg_left hq.le) (e ▸ hr)) v R) :=
  ParallelProofs.heldA_split hq hq' hr e v R

end SSA.Std
