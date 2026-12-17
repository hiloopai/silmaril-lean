module

import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
import Silmaril.SSA.KrishnaswamiSoundRuns.Std.SoundRunsOrder.Defs
import Silmaril.SSA.NativeRATotal.Thms

/-! Independent clients of [Neel Krishnaswami's SSA-v2](../../../NOTICES/KrishnaswamiSSA/README.md).
The projection example uses the actual unflagged uniformity and effect-transfer rules. -/

namespace SSA.RAUnifClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open SSA.Ref (CRuleD16)
open scoped ProdAlg

noncomputable section

/-- Use every rule allowed without a pool uniformity hypothesis. -/
abbrev rules (b : Bool) (k : CRuleD16) : Prop :=
  k ≠ .acquire1 ∧ (b = false ∨ (k ≠ .fixUnif ∧ k ≠ .eqEffectReg ∧ k ≠ .eqEffectLab))

theorem flags : rules false .fixUnif ∧ rules false .eqEffectReg ∧ rules false .eqEffectLab ∧
    rules true .fixUnifN ∧ ¬rules true .fixUnif ∧ ¬rules true .eqEffectReg ∧
    ¬rules true .eqEffectLab ∧ ¬rules false .acquire1 ∧ ¬rules true .acquire1 :=
  by repeat' first | decide | constructor

private theorem uniform : rules true .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => absurd h (by decide)

private theorem a1 (b : Bool) : ¬rules b .acquire1 := fun h => h.1 rfl

private theorem ee : ¬rules true .eqEffectReg ∧ ¬rules true .eqEffectLab := by decide

/-- The earlier premise for this selector is exactly full pool uniformity. -/
theorem earlierGuard :
    (∀ b, rules b .fixUnif → (poolEqRuns ℕ).Unif) ↔ (poolEqRuns ℕ).Unif :=
  ⟨fun h => h false (by decide), fun h _ _ => h⟩

private abbrev Der := Va743ddf4.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) rules

private abbrev valLabel : SSA.Std.sigD16.LTy := .arr (.base .val)
private abbrev pairLabel := valLabel.prod valLabel
private abbrev Lab (k m : SSA.Std.sigD16.LTy) := CTm (thr ℕ) [] .nil k (.lab m)
private abbrev project : Lab pairLabel valLabel := .fst .stoup
private abbrev stepPair : Lab (.prod valLabel pairLabel) pairLabel :=
  .pair (.fst .stoup) (.fst (.snd .stoup))
private abbrev left : Lab valLabel valLabel := .fix .stoup project
private abbrev right : Lab valLabel valLabel := .fst (.fix .stoup stepPair)

variable (L : LTyR (thr ℕ).parts [] valLabel)

private theorem projectTy : Der (.lab .part (.prod L L) project L) :=
  .fst (by decide) .part (.stoup (by decide) .part)

private theorem pairTy : Der (.lab .part (.prod L (.prod L L)) stepPair (.prod L L)) :=
  .pair (by decide) .part (.fst (by decide) .part (.stoup (by decide) .part))
    (.fst (by decide) .part (.snd (by decide) .part (.stoup (by decide) .part)))

/-- Simulate the pair loop by projection. Substitution gives the same round
on both sides, while the two loop terms differ. -/
theorem projection : Der (.eqLab false L left right L) := by
  exact .fixUnif (by decide) (h := project) (t' := stepPair) (.fst .stoup)
    (.stoup (by decide) .part) (projectTy L) (pairTy L) (projectTy L)
    (.reflLab (by decide) (.fst (by decide) .part (pairTy L)))

private theorem leftTy : Der (.lab .part L left L) :=
  .fix (by decide) (.stoup (by decide) .part) (projectTy L)

private theorem rightTy : Der (.lab .part L right L) :=
  .fst (by decide) .part (.fix (by decide) (.stoup (by decide) .part) (pairTy L))

/-- Use the false equation in an effect premise of a typing. -/
theorem transfer : Der (.lab .part L left L) :=
  .eqEffectLab (b' := false) (by decide) .part (leftTy L) rfl (projection L) (rightTy L)

end
end SSA.RAUnifClient
