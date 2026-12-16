module

public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Judge.Defs
import Silmaril.Proofs.SSA.KrishnaswamiDesignations.Ref.Judge

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Judge.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

variable {I : Model 𝔸 𝒟 W}

variable {I : Interpretation 𝔸 𝒟 W}

/-- Theory 6.2 (b). -/
theorem SubD.sound : {Γ : Ctx S} → {l : S.LTy} → {L M : LTyR I Γ l} → SubD L M → L.Sub M :=
  @SubD.proof_sound 𝔸 _ _ S 𝒟 W _ I

theorem SubD.refl : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → SubD L L
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.le_refl _)
  | _, _, .prod L M => .prod (SubD.refl L) (SubD.refl M)
  | _, _, .top => .top

/-- `L ≤ L · δ`: a label may be used where more is done after it. -/
theorem SubD.seq : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → (δ : Fx) → SubD L (L.seq δ)
  | _, _, .arr _ _ _, _ => .arr (fun _ _ h => h) (Fx.both_le_left _ _)
  | _, _, .prod L M, δ => .prod (SubD.seq L δ) (SubD.seq M δ)
  | _, _, .top, _ => .top

/-- `L^1 ≤ L` -/
theorem SubD.set_one : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → SubD (L.set Fx.one) L
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.one_le _)
  | _, _, .prod L M => .prod (SubD.set_one L) (SubD.set_one M)
  | _, _, .top => .top

/-- `L ≤ L°`: the effects can be left out. -/
theorem SubD.set_none : {Γ : Ctx S} → {l : S.LTy} → (L : LTyR I Γ l) → SubD L (L.set Fx.none)
  | _, _, .arr _ _ _ => .arr (fun _ _ h => h) (Fx.le_none _)
  | _, _, .prod L M => .prod (SubD.set_none L) (SubD.set_none M)
  | _, _, .top => .top

variable {I : Model 𝔸 𝒟 W}

section Indep

variable {Γ : Ctx S} {l k : S.LTy} {L L' : LTyR I♭ Γ l}

/-- An equation between regions is the two typings with the effects left out, and the
agreement. -/
theorem eqReg_iff {r r' : RTm I♭ Γ l .reg} {P : Assn I♭ Γ} :
    EqReg L r r' P ↔ TypReg L r P ∧ TypReg L r' P ∧ AgreeReg r r' P := by
  rw [EqReg, validReg_none_iff, validReg_none_iff]

/-- An equation between label terms is the two typings with the effects left out, and the
agreement. -/
theorem eqLab_iff {t t' : RTm I♭ Γ l (.lab k)} {M : LTyR I♭ Γ k} :
    EqLab L t t' M ↔ TypLab L t M ∧ TypLab L t' M ∧ AgreeLab t t' M := by
  rw [EqLab, validLab_none_iff, validLab_none_iff]

/-- An equation between regions does not depend on the effects of its label type (note 1.4,
5.6). -/
theorem eqReg_congr (hL : L.set Fx.none = L'.set Fx.none) {r r' : RTm I♭ Γ l .reg}
    {P : Assn I♭ Γ} : EqReg L r r' P ↔ EqReg L' r r' P := by
  rw [eqReg_iff, eqReg_iff, typReg_congr hL, typReg_congr hL]

/-- An equation between label terms does not depend on the effects of its label types (note
1.4, 5.6). -/
theorem eqLab_congr (hL : L.set Fx.none = L'.set Fx.none) {M M' : LTyR I♭ Γ k}
    (hM : M.set Fx.none = M'.set Fx.none) {t t' : RTm I♭ Γ l (.lab k)} :
    EqLab L t t' M ↔ EqLab L' t t' M' := by
  rw [eqLab_iff, eqLab_iff, typLab_congr hL hM, typLab_congr hL hM, agreeLab_congr hM]

end Indep

end Ref

end SSA.Designated
