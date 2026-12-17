module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotBelow.Defs
import Silmaril.Proofs.SSA.KrishnaswamiStartedTotal.Conc.TotBelow

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotBelow.lean` at `5f8fd950`.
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy}

/-- (T↓) is inside (T⇓). -/
theorem scTotBelow_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotBelow T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A :=
  proof_scTotBelow_validAt_cl h

/-- Threadwise total validity implies hereditary closure. -/
theorem scTot_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A :=
  proof_scTot_validAt_cl h

/-- (T⇓) at a holding gives validity on runs. -/
theorem scTotCl_safe_validP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : (scTotCl T).safe Post D c q) : ValidP Post D c q :=
  proof_scTotCl_safe_validP h

/-- (T⇓) forgets to the meaning of the partial mode. -/
theorem scTotCl_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotCl T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A :=
  proof_scTotCl_validAt_runs h

/-- (T⇓) is a lower set of the order on runs. -/
theorem scTotCl_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => Pool.LeRet I.Mt T.sem D c c' q.1 :=
  proof_scTotCl_sub_leRet hW1

end SSA.V5f8fd950.Ref
