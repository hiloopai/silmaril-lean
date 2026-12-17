module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Defs

/- Neel Krishnaswami, ssa-v2, lean/SSA/SC/Conc/TotBelow.lean
   Revision 18441d559317ae12b4923737e10daf7ca64b1f30. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Designated.Ref

open _root_.SSA.Ref _root_.SSA.Designated.SC

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {l : S.LTy}

theorem _root_.SSA.Ref.proof_postP_subset_postPT (Post : PostL T l) (o : Obs) (O : Finset ℕ) :
    postP Post o ⊆ {y | ∃ O', y ∈ postPT Post o O O'} := by
  rintro y ⟨O', hy⟩
  cases o with
  | none => exact ⟨O, hy, fun _ => rfl⟩
  | obs m₀ O₀ => exact ⟨O', hy, fun h => by cases h⟩

theorem _root_.SSA.Ref.proof_scTotBelow_safe_totBelow {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : (scTotBelow T).safe Post D c q) {m : WithTop ℕ} {O : Finset ℕ}
    (ha : q.2.Allows m O) :
    SSA.SC.Pool.TotBelow I.Mt T.sem T.lvl (fun O' _ => postPT Post q.2 O O') D c q.1 m O := by
  obtain ⟨-, D₁, w, hD, hle, hw⟩ := h
  exact ⟨D₁, w, hD, hle, hw m O ha⟩

theorem _root_.SSA.Ref.proof_scTot_validAt_below {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scTotBelow T).ValidAt Post s c A := fun q hq D hD hK => by
  have hv : ValidP Post D c q := scPart_validAt_runs (scTot_forget h) q hq D hD hK
  exact ⟨hv, D, c, subset_rfl,
    Pool.LeR.refl (hv.conseq (fun _ _ _ => trivial) fun _ => subset_rfl), h q hq D hD hK⟩

theorem _root_.SSA.Ref.proof_scTotBelow_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotBelow T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => Pool.LeRet I.Mt T.sem D c c' q.1 := by
  rintro l Post D c c' q hK hle ⟨hv, D₁, w, hD, hw, ht⟩
  exact ⟨scRuns_sub_leRet hW1 hK hle hv, D₁, w, hD, (hle.mono hD).trans hw, ht⟩

theorem _root_.SSA.Ref.proof_scTotBelow_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotBelow T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A := fun q hq D hD hK => (h q hq D hD hK).1

theorem _root_.SSA.Ref.proof_scTotBelow_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotBelow T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A := fun q hq D hD hK m O ha => by
  have h1 := h q hq D hD hK
  exact SSA.SC.Pool.TotBelow.totCl (fun _ _ _ _ => subset_rfl)
    (h1.1.conseq (fun _ => proof_postP_subset_postPT Post _ O) fun _ => subset_rfl)
    (proof_scTotBelow_safe_totBelow h1 ha)

theorem _root_.SSA.Ref.proof_scTot_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A :=
  proof_scTotBelow_validAt_cl (proof_scTot_validAt_below h)

theorem _root_.SSA.Ref.proof_scTotCl_safe_validP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : (scTotCl T).safe Post D c q) : ValidP Post D c q := by
  obtain ⟨m, O, ha⟩ := exists_allows q.2
  exact (h m O ha).validRuns.conseq (fun _ _ ⟨O', hy, _⟩ => ⟨O', hy⟩) fun _ _ ⟨_, hr⟩ => hr.elim

theorem _root_.SSA.Ref.proof_scTotCl_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotCl T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A := fun q hq D hD hK => proof_scTotCl_safe_validP (h q hq D hD hK)

theorem _root_.SSA.Ref.proof_scTotCl_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => Pool.LeRet I.Mt T.sem D c c' q.1 := by
  intro l Post D c c' q hK hle h m O ha
  have hv := scRuns_sub_leRet hW1 hK hle (proof_scTotCl_safe_validP h)
  exact SSA.SC.Pool.TotCl.of_le
    (hv.conseq (fun _ => proof_postP_subset_postPT Post _ O) fun _ _ hr => hr.elim) subset_rfl hle
    (h m O ha)

end Designated.Ref

end SSA
