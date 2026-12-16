module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Judge.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Ref.Judge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Judge.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]

variable {I : ModelD16 𝔸 S W}

/-- Theory 6.2 (b). -/
theorem SubDD16.sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyRD16 I Γ l} → SubDD16 L M → L.Sub M :=
  @SubDD16.proof_sound 𝔸 _ _ S W _ I

theorem SubDD16.refl : {Γ : Ctx S} → {l : S.LTy} → (L : LTyRD16 I Γ l) → SubDD16 L L
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.le_refl _)
  | _, _, .prod L M => .prod (SubDD16.refl L) (SubDD16.refl M)
  | _, _, .top => .top

/-- `L ≤ L · δ`: a label may be used where more is done after it. -/
theorem SubDD16.seq : {Γ : Ctx S} → {l : S.LTy} → (L : LTyRD16 I Γ l) → (δ : Fx) → SubDD16 L (L.seq δ)
  | _, _, .arr _ _ _, _ => .arr (fun _ _ h => h) (Fx.both_le_left _ _)
  | _, _, .prod L M, δ => .prod (SubDD16.seq L δ) (SubDD16.seq M δ)
  | _, _, .top, _ => .top

/-- `L^1 ≤ L` -/
theorem SubDD16.set_one : {Γ : Ctx S} → {l : S.LTy} → (L : LTyRD16 I Γ l) → SubDD16 (L.set Fx.one) L
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.one_le _)
  | _, _, .prod L M => .prod (SubDD16.set_one L) (SubDD16.set_one M)
  | _, _, .top => .top

/-- `L ≤ L°`: the effects can be left out. -/
theorem SubDD16.set_none : {Γ : Ctx S} → {l : S.LTy} → (L : LTyRD16 I Γ l) → SubDD16 L (L.set Fx.none)
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.le_none _)
  | _, _, .prod L M => .prod (SubDD16.set_none L) (SubDD16.set_none M)
  | _, _, .top => .top

section Indep

variable {Γ : Ctx S} {l k : S.LTy} {L L' : LTyRD16 I Γ l}

/-- An equation between regions is the two typings with the effects left out, and the
agreement. -/
theorem eqReg_iffD16 {r r' : RTmD16 I Γ l .reg} {P : AssnD16 I Γ} :
    EqRegD16 L r r' P ↔ TypRegD16 L r P ∧ TypRegD16 L r' P ∧ AgreeRegD16 r r' P := by
  rw [EqRegD16, validReg_none_iffD16, validReg_none_iffD16]

/-- An equation between label terms is the two typings with the effects left out, and the
agreement. -/
theorem eqLab_iffD16 {t t' : RTmD16 I Γ l (.lab k)} {M : LTyRD16 I Γ k} :
    EqLabD16 L t t' M ↔ TypLabD16 L t M ∧ TypLabD16 L t' M ∧ AgreeLabD16 t t' M := by
  rw [EqLabD16, validLab_none_iffD16, validLab_none_iffD16]

/-- An equation between regions does not depend on the effects of its label type (note 1.4,
5.6). -/
theorem eqReg_congrD16 (hL : L.set Fx.none = L'.set Fx.none) {r r' : RTmD16 I Γ l .reg}
    {P : AssnD16 I Γ} : EqRegD16 L r r' P ↔ EqRegD16 L' r r' P := by
  rw [eqReg_iffD16, eqReg_iffD16, typReg_congrD16 hL, typReg_congrD16 hL]

/-- An equation between label terms does not depend on the effects of its label types (note
1.4, 5.6). -/
theorem eqLab_congrD16 (hL : L.set Fx.none = L'.set Fx.none) {M M' : LTyRD16 I Γ k}
    (hM : M.set Fx.none = M'.set Fx.none) {t t' : RTmD16 I Γ l (.lab k)} :
    EqLabD16 L t t' M ↔ EqLabD16 L' t t' M' := by
  rw [eqLab_iffD16, eqLab_iffD16, typLab_congrD16 hL hM, typLab_congrD16 hL hM, agreeLab_congrD16 hM]

end Indep

end Ref

end SSA
