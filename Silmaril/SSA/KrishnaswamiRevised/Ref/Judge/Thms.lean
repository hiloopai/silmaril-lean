module

public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Ref.Judge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 S W}

/-- Theory 6.2 (b). -/
theorem SubDRev.sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyR I Γ l} → SubDRev L M → L.SubRev M :=
  @SubDRev.proof_sound 𝔸 _ _ S W _ I

theorem SubDRev.refl : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → SubDRev L L
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.le_refl _)
  | _, _, .prod L M => .prod (SubDRev.refl L) (SubDRev.refl M)
  | _, _, .top => .top

/-- `L ≤ L · δ`: a label may be used where more is done after it. -/
theorem SubDRev.seq : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → (δ : Fx) → SubDRev L (L.seq δ)
  | _, _, .arr _ _ _, _ => .arr (fun _ _ h => h) (Fx.both_le_left _ _)
  | _, _, .prod L M, δ => .prod (SubDRev.seq L δ) (SubDRev.seq M δ)
  | _, _, .top, _ => .top

/-- `L^1 ≤ L` -/
theorem SubDRev.set_one : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → SubDRev (L.set Fx.one) L
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.one_le _)
  | _, _, .prod L M => .prod (SubDRev.set_one L) (SubDRev.set_one M)
  | _, _, .top => .top

/-- `L ≤ L°`: the effects can be left out. -/
theorem SubDRev.set_none : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → SubDRev L (L.set Fx.none)
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.le_none _)
  | _, _, .prod L M => .prod (SubDRev.set_none L) (SubDRev.set_none M)
  | _, _, .top => .top

end Ref

end SSA
