module

import Silmaril.SSA.KrishnaswamiRAUnifFalse.Thms
import Silmaril.SSA.KrishnaswamiEqEffect.SC.Std.EqExample.Thms
import Silmaril.SSA.KrishnaswamiRoTot.SC.Std.EqExample.Thms
import Silmaril.SSA.NativeRATotal.Thms

/-! Independent clients of [Neel Krishnaswami's SSA-v2](../../../NOTICES/KrishnaswamiSSA/README.md).
The projection example uses the actual unflagged uniformity and effect-transfer rules. -/

namespace SSA.RAUnifClient

open Designated Designated.Ref Designated.SC Designated.SC.Std Nom SepAlg
open scoped ProdAlg

noncomputable section

/-- Use every rule allowed without a pool uniformity hypothesis. -/
abbrev rules (b : Bool) (k : V029ee33c.Ref.CRule) : Prop :=
  k ≠ .acquire1 ∧ (b = false ∨ (k ≠ .fixUnif ∧ k ≠ .eqEffectReg ∧ k ≠ .eqEffectLab))

theorem flags : rules false .acquire ∧ rules false .fixUnif ∧ rules false .eqEffectReg ∧ rules false .eqEffectLab ∧
    rules true .fixUnifN ∧ rules false .roInvTot ∧ ¬rules true .fixUnif ∧ ¬rules true .eqEffectReg ∧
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

/-- Permitting the same rule at true restores the full hypothesis. -/
theorem whenEnabled {Rl : Bool → V029ee33c.Ref.CRule → Prop} (on : Rl true .fixUnif) :
    (Rl true .fixUnif → (poolEqRuns ℕ).Unif) ↔ (poolEqRuns ℕ).Unif :=
  ⟨fun h => h on, fun h _ => h⟩

private abbrev Der := V029ee33c.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) rules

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

private abbrev both (b : Bool) (k : V029ee33c.Ref.CRule) := rules b k ∨ k = .fixUnif

private abbrev BothDer := V029ee33c.Ref.CDerOn (specs ℕ).lift (Vff77e904.SC.Std.eff ℕ) (ax ℕ) both

private theorem allowBoth {j} (h : Der j) : BothDer j :=
  h.mono fun _ _ k => .inl k

/-- Enabling uniformity at both flags suffices to derive the same projection at true. -/
theorem projectionTrue : BothDer (.eqLab true L left right L) :=
  .fixUnif (.inr rfl) (h := project) (t' := stepPair) (.fst .stoup)
    (.stoup (by decide) .part) (allowBoth (projectTy L)) (allowBoth (pairTy L))
    (allowBoth (projectTy L)) (.reflLab (by decide) (.fst (by decide) .part (allowBoth (pairTy L))))

/-- The false-only selector's guard no longer suffices for RA soundness. -/
theorem projectionTrueRuns (hU : (poolEqRuns ℕ).Unif) : CEqLabRuns (poolEqRuns ℕ) L left right L := by
  have d := projectionTrue L
  have na (b) : ¬ both b .acquire1 := by simp [both, rules]
  have ne : ¬ both true .eqEffectReg ∧ ¬ both true .eqEffectLab := by decide
  fail_if_success exact V75aa5910.RAV.sound_ra_std_unifTrue (Rl := both) uniform na ne d
  exact V75aa5910.RAV.sound_ra_std_unifTrue (Rl := both) (fun _ => hU) na ne d

private theorem leftTy : Der (.lab .part L left L) :=
  .fix (by decide) (.stoup (by decide) .part) (projectTy L)

private theorem rightTy : Der (.lab .part L right L) :=
  .fst (by decide) .part (.fix (by decide) (.stoup (by decide) .part) (pairTy L))

/-- Use the false equation in an effect premise of a typing. -/
theorem transfer : Der (.lab .part L left L) :=
  .eqEffectLab (b' := false) (by decide) .part (leftTy L) rfl (projection L) (rightTy L)

private abbrev R := RAV.overT ℕ
private abbrev entry := Designated.Ref.obsA (thr ℕ) [] ⊤ ∅
private abbrev givenBack := (Designated.Ref.obsA (thr ℕ) [.base .val] ⊤ ∅).star post7
private abbrev value : Tm SSA.Std.sigD16 .pure [] (.base .val) := SSA.Std.numTD16 7
private abbrev applyLeft := left.app value

local instance : SepAlg (LPart ℕ (Heap ℕ) (thr ℕ).Fml) := NomSepAlg.toSepAlg ℕ

private theorem entrySeven : entry.Entails (givenBack.subst (value.lg (c := .nil))) := by
  intro γ q hq
  rw [subst_sat]
  refine ⟨q, emp, hq, ⟨?_, rfl, rfl⟩, join_emp q⟩
  lg_simp
  rw [mem_isNum, Designated.SC.Std.val_var_z, val_numT]
  exact ⟨rfl, rfl⟩

private theorem closedLeft : Der (.reg .part lty7 applyLeft entry Fx.one) := by
  let d : Der (.eqReg false lty7 applyLeft (right.app value) (givenBack.subst (value.lg (c := .nil)))) :=
    .congApp (by decide) (projection lty7) value
  refine .conseq (by decide) .part ?_ entrySeven
  exact .eqEffectReg (ε₀ := Fx.one) (b' := false) (by decide) .part
    (.app (by decide) .part (transfer lty7) value (Fx.le_refl _)) d
    (.app (by decide) .part (rightTy lty7) value (Fx.le_refl _))

private theorem seven : Der (.reg .tot lty7 exit7 entry Fx.one) := by
  unfold exit7 lty7
  refine .conseq (by decide) .tot ?_ entrySeven
  exact .app (rules := rules) (by decide) .tot (.stoup (by decide) .tot) _ (Fx.le_refl _)

private theorem allocationDer (b : Bool) : Der (.eqReg b lty7 prog3 exit7 entry) :=
  (V029ee33c.SC.Std.prog3_eq b).mono fun _ _ k => ⟨k.1.2, .inr ⟨k.2.2, k.1.1⟩⟩

/-- The projected loops are equal at the SC relation used by RA. -/
theorem projectionRuns : CEqLabRuns (poolEqRuns ℕ) L left right L :=
  V75aa5910.RAV.sound_ra_std_unifTrue uniform a1 ee (projection L)

/-- The allocation/read/free equation holds at either flag. -/
theorem allocationRuns (b : Bool) :
    CEqRegRuns (poolEqRuns ℕ) lty7 prog3 exit7 entry :=
  V75aa5910.RAV.sound_ra_std_unifTrue uniform a1 ee (allocationDer b)

/-- The native partial triple uses both transfers and the false uniformity rule. -/
theorem partialLoop :
    R.PoolTripleV (St.init (applyLeft.den ()).forget) (R.upPre {emp})
      (RAV.plusR (R.upQ (fun _ => exitPost givenBack (Obs.obs ⊤ ∅)) ∅)) := by
  apply V75aa5910.RAV.run_triple_std_unifTrue uniform a1 ee closedLeft
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- The direct exit returns the full observation required by total mode. -/
theorem totalSeven :
    R.PoolTripleTotalV (St.init ((exit7 (𝔸 := ℕ) (Γ := [])).den ()).forget) (R.upPre {emp})
      (RAV.plusR (R.upQ (fun _ => exitPostT post7) ∅)) := by
  apply V75aa5910.RAV.run_tripleTotal_std_unifTrue uniform a1 ee seven
  rintro _ rfl
  exact ⟨rfl, rfl⟩

/-- The loop of the partial typing immediately takes the return edge. -/
theorem loopReturns :
    applyLeft.den () = (exit7 (𝔸 := ℕ) (Γ := [])).den () := by
  let v := (model ℕ).val (value.lg (c := .nil)) ()
  change Tree.bind (Tree.dagger (project.den ()) v) Tree.ret = Tree.ret v
  rw [Tree.bind_ret, Tree.dagger_fix, show project.den () v = Tree.ret (.inl v) from rfl,
    Tree.ret_bind]
  rfl

/-- The precondition of the total triple has a current initialized history.
There really is a returning native schedule. -/
theorem initialized :
    ∃ B x V n, RAV.RPoolExitsV R.MR
      (St.init (applyLeft.den ()).forget, RAV.Views.init (R.vlift emp)) (R.lift emp) B x V n := by
  rw [loopReturns]
  exact NativeRATotal.exists_exit R totalSeven ⟨R.erase_lift emp, R.cur_lift emp⟩ (join_emp _)

/-- The preceding rule set and soundness theorem still interpret the same
allocation equation with the stronger, two-flag guard. -/
theorem previousAllocation (b : Bool) :
    CEqRegRuns (poolEqRuns ℕ) lty7 prog3 exit7 entry :=
  V933cfb5a.RAV.sound_ra_std (fun _ h => (h.2.2 rfl).elim) (Va743ddf4.SC.Std.prog3_eq b)

end
end SSA.RAUnifClient
