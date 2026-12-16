module

public import Silmaril.Proofs.SSA.BasePreservation.Endpoints.Typing

/-! Recover the exact grade when one side is known. -/

public section

namespace SSA.BasePreservation.Endpoints.Proofs

open Ref SSA.Std BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
  {S : Specs (model N)} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k}
  {r s : RTm (model N) Γ l .reg} {t u : RTm (model N) Γ l (.lab k)}
  {P : Assn (model N) Γ} {ε : Fx}

variable (ha : ∀ {Δ j} X (x y : RTm (model N) Δ j .reg) Q, ¬ S.ax X x y Q)
include ha

theorem reg_effect (e : D S (.eqReg L r s P)) :
    D S (.reg .part L r P ε) ↔ D S (.reg .part L s P ε) := by
  obtain ⟨a, b⟩ := region ha e
  exact ⟨fun d => .eqEffectReg b (.symmReg e) d, fun d => .eqEffectReg a e d⟩

theorem lab_effect (e : D S (.eqLab L t u M)) :
    D S (.lab .part L t M) ↔ D S (.lab .part L u M) := by
  obtain ⟨a, b⟩ := label ha e
  have h := M.set_set .none .none
  exact ⟨fun d => .eqEffectLab b h (.symmLab e) d, fun d => .eqEffectLab a h e d⟩

theorem reg_beta_iff (b : RegBeta r s) :
    D S (.eqReg L r s P) ↔ D S (.reg .part L r P Fx.none) ∧ D S (.reg .part L s P Fx.none) := by
  refine ⟨region ha, fun ⟨d, f⟩ => ?_⟩
  cases b with
  | let_ => exact .letBeta d f
  | prod => exact .prodBeta d f
  | inl => exact .sumBetaL d f
  | inr => exact .sumBetaR d f
  | slet => exact .stoupBetaReg d f

theorem lab_beta_iff (b : LabBeta t u) :
    D S (.eqLab L t u M) ↔ D S (.lab .part L t (M.set .none)) ∧ D S (.lab .part L u (M.set .none)) := by
  refine ⟨label ha, fun ⟨d, f⟩ => .effEqLab ?_ rfl (M.set_set .none .none)⟩
  cases b with
  | fst => exact .andBeta1 d f
  | snd => exact .andBeta2 d f
  | fix => exact .fixBeta d f
  | slet => exact .stoupBetaLab d f

end SSA.BasePreservation.Endpoints.Proofs
