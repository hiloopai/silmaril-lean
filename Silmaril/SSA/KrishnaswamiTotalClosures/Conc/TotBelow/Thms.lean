module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Conc.TotBelow.Defs
import Silmaril.Proofs.SSA.KrishnaswamiTotalClosures.Conc.TotBelow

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

/-- Realize a partial post at some exit lockset of the total post. -/
theorem _root_.SSA.Ref.postP_subset_postPT (Post : PostL T l) (o : Obs) (O : Finset ℕ) :
    postP Post o ⊆ {y | ∃ O', y ∈ postPT Post o O O'} :=
  proof_postP_subset_postPT Post o O

/-- (T↓) at a holding gives (T↓) at its part, at each level and lockset that the token allows. -/
theorem _root_.SSA.Ref.scTotBelow_safe_totBelow {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : (scTotBelow T).safe Post D c q) {m : WithTop ℕ} {O : Finset ℕ}
    (ha : q.2.Allows m O) :
    SSA.SC.Pool.TotBelow I.Mt T.sem T.lvl (fun O' _ => postPT Post q.2 O O') D c q.1 m O :=
  proof_scTotBelow_safe_totBelow h ha

/-- Threadwise total validity supplies its own witness. -/
theorem _root_.SSA.Ref.scTot_validAt_below {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scTotBelow T).ValidAt Post s c A :=
  proof_scTot_validAt_below h

/-- (T↓) is a lower set of the order on runs. -/
theorem _root_.SSA.Ref.scTotBelow_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotBelow T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => Pool.LeRet I.Mt T.sem D c c' q.1 :=
  proof_scTotBelow_sub_leRet hW1

/-- (T↓) forgets to the meaning of the partial mode: what is valid for (T↓) is valid on
runs. -/
theorem _root_.SSA.Ref.scTotBelow_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotBelow T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A :=
  proof_scTotBelow_validAt_runs h

/-- (T↓) is inside (T⇓). -/
theorem _root_.SSA.Ref.scTotBelow_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotBelow T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A :=
  proof_scTotBelow_validAt_cl h

/-- Threadwise total validity implies hereditary closure. -/
theorem _root_.SSA.Ref.scTot_validAt_cl {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTot T).ValidAt Post s c A) :
    (scTotCl T).ValidAt Post s c A :=
  proof_scTot_validAt_cl h

/-- (T⇓) at a holding gives validity on runs. -/
theorem _root_.SSA.Ref.scTotCl_safe_validP {Post : PostL T l} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : (scTotCl T).safe Post D c q) : ValidP Post D c q :=
  proof_scTotCl_safe_validP h

/-- (T⇓) forgets to the meaning of the partial mode. -/
theorem _root_.SSA.Ref.scTotCl_validAt_runs {Post : PostL T l} {s : Finset 𝔸} {c : T.Tr (I.lab l)}
    {A : Set (LPart 𝔸 W T.Fml)} (h : (scTotCl T).ValidAt Post s c A) :
    (scRuns T).ValidAt Post s c A :=
  proof_scTotCl_validAt_runs h

/-- (T⇓) is a lower set of the order on runs. -/
theorem _root_.SSA.Ref.scTotCl_sub_leRet (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Sub fun D c c' (q : LPart 𝔸 W T.Fml) => Pool.LeRet I.Mt T.sem D c c' q.1 :=
  proof_scTotCl_sub_leRet hW1

end Designated.Ref

end SSA
