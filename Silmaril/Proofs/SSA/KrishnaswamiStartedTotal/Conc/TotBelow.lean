module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotBelow.Defs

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

theorem proof_scTotBelow_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotBelow T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A := fun q hq D hD hK m O ha => by
  have h1 := h q hq D hD hK
  exact V5f8fd950.SC.Pool.TotBelow.totCl (fun _ _ _ _ => subset_rfl)
    (h1.1.conseq (fun _ => postP_subset_postPT Post _ O) fun _ => subset_rfl)
    (scTotBelow_safe_totBelow h1 ha)

theorem proof_scTot_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A :=
  proof_scTotBelow_validAt_cl (scTot_validAt_below h)

theorem proof_scTotCl_safe_validP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : (scTotCl T).safe Post D c q) : ValidP Post D c q := by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h m O ha).validRuns.conseq (fun _ _ ⟨O', hy, _⟩ => ⟨O', hy⟩) fun _ _ ⟨_, hr⟩ => hr.elim

theorem proof_scTotCl_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotCl T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A := fun q hq D hD hK => proof_scTotCl_safe_validP (h q hq D hD hK)

theorem proof_scTotCl_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => Pool.LeRet I.Mt T.sem D c c' q.1 := by
  intro l Post D c c' q hK hle h m O ha
  have hv := scRuns_sub_leRet hW1 hK hle (proof_scTotCl_safe_validP h)
  exact V5f8fd950.SC.Pool.TotCl.of_le
    (hv.conseq (fun _ => postP_subset_postPT Post _ O) fun _ _ hr => hr.elim) subset_rfl hle
    (h m O ha)

end SSA.V5f8fd950.Ref
