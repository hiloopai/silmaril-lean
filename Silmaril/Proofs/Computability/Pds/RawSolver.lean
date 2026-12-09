module

public import Silmaril.Computability.Pds.RawSolver.Defs
public import Silmaril.Computability.Pds.PackSolver.Thms
public import Silmaril.Computability.Pds.Preflight.Thms
public import Silmaril.Computability.Pds.RawClass.Thms
public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Computability.Pds.Normalize.Thms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.RawSolver

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Pack
open Silmaril.Computability.Pds.Store
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Wire
open Silmaril.Computability.Pds.PackSolver
open Silmaril.Computability.Pds.Preflight
open Silmaril.Computability.Pds.RawSolver
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.Pds.RawClass
open Silmaril.Computability.UniformHaltingClock
open Turing

/-! ## The bound -/

theorem clBound_poly (L : Nat) : Clause.clBound L ≤ 1000000 * (L + 4) ^ 6 := by
  unfold Clause.clBound Clause.clSweep Clause.clRound Clause.clLoc Clause.clStep Table.swRound
    Clause.cnSweep Clause.cnRound Clause.ddSweep Clause.ddRound
  ring_nf
  have := Nat.zero_le (L ^ 6)
  linarith [Nat.zero_le L, Nat.zero_le (L ^ 2), Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 4),
    Nat.zero_le (L ^ 5)]

theorem add_four_le (L : Nat) : L + 4 ≤ 2 ^ (L + 2) := by
  induction L with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem clBound_exp (L : Nat) : Clause.clBound L ≤ 2 ^ (6 * L + 32) := by
  have h1 := clBound_poly L
  have h2 : (L + 4) ^ 6 ≤ (2 ^ (L + 2)) ^ 6 := Nat.pow_le_pow_left (add_four_le L) 6
  have h3 : (1000000 : Nat) ≤ 2 ^ 20 := by decide
  calc Clause.clBound L ≤ 1000000 * (L + 4) ^ 6 := h1
    _ ≤ 2 ^ 20 * (2 ^ (L + 2)) ^ 6 := Nat.mul_le_mul h3 h2
    _ = 2 ^ (6 * L + 32) := by rw [← pow_mul, ← pow_add]; ring_nf

/-- **The whole charge, against the clock**: the validator's polynomial, the packer's linear
charge and the prepared query's single exponential in a frame at most half the input. -/
theorem succ_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self

theorem cube_le (m : Nat) : 50 * (m + 1) ^ 3 + 2 ≤ 2 ^ (65 * m + 903) := by
  have h1 : (m + 1) ^ 3 ≤ (2 ^ m) ^ 3 := Nat.pow_le_pow_left (succ_le_two_pow m) 3
  have h2 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, Nat.mul_comm]
  have h3 : 2 ^ (3 * m + 6) = 2 ^ (3 * m) * 64 := by rw [pow_add]; rfl
  have h5 : 1 ≤ 2 ^ (3 * m) := Nat.one_le_two_pow
  have h6 : 2 ^ (3 * m + 6) ≤ 2 ^ (65 * m + 903) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem total_le (m n a b c : Nat) (ha : a ≤ Clause.clBound m) (hb : b ≤ 50 * (m + 1) ^ 3)
    (hn : 2 * n ≤ m + 12) (hc : c ≤ 2 ^ (129 * (n + 1)) + 2) :
    a + b + c ≤ rawClock.exponentialBudget m := by
  have p3' := cube_le m
  have e : 129 * (n + 1) ≤ 65 * m + 903 := by omega
  have p1 : 2 ^ (129 * (n + 1)) ≤ 2 ^ (65 * m + 903) := Nat.pow_le_pow_right (by decide) e
  have p2 : Clause.clBound m ≤ 2 ^ (65 * m + 903) :=
    (clBound_exp m).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have q1 : 2 ^ (65 * m + 905) = 2 ^ (65 * m + 903) * 2 ^ 2 := by
    rw [← pow_add]
  have q2 : (2 : Nat) ^ 2 = 4 := rfl
  have p4 : 2 ^ (65 * m + 905) ≤ 2 ^ (1024 * (m + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  show a + b + c ≤ 2 ^ (1024 * (m + 1) ^ 1)
  rw [pow_one]
  omega

/-! ## The start -/

theorem initList_rawSolver (bs : List Bool) :
    Turing.initList rawSolver.tm (bs.map rawSolver.inputSymbol)
      = frontCfg (Turing.initList (preflight packDown) bs) wStart (fun _ => []) := by
  have hb : bs.map rawSolver.inputSymbol = bs := by
    show bs.map (Equiv.refl Bool) = bs
    simp [Equiv.coe_refl]
  rw [hb]
  show (⟨some _, _, _⟩ : TM2.Cfg oalph (OLbl FLbl) OSt) = ⟨some _, _, _⟩
  congr 1
  funext k
  rcases k with (s | d) | x
  · cases s <;> rfl
  · cases d <;> rfl
  · cases x <;> rfl

theorem l_none_of_halted {Λ : Type} {M : Λ → TM2.Stmt (extAlph alph packDown.Δ) Λ St}
    {c : TM2.Cfg (extAlph alph packDown.Δ) Λ St} (h : Halted M c) : c.l = none := by
  obtain ⟨l, v, S⟩ := c
  cases l with
  | none => rfl
  | some l => exact absurd h (by simp [Halted, TM2.step])

/-- The preflight, at the front's types. -/
abbrev preF : FLbl → TM2.Stmt palph FLbl St := preProgram packDown

/-! ## Rejection -/

/-- **Everything the validator rejects, the solver rejects**, in the validator's own count. -/
theorem rawSolver_reject {bs : List Bool} (hc : Clause.clLang bs = false) :
    ∃ steps, RawReturns rawSolver bs false steps ∧ steps ≤ Clause.clBound bs.length := by
  obtain ⟨j, c, hj, _, hhalt, hacc, hpre, hph⟩ := preflight_reject packDown bs hc
  have hvar : (vcfg packDown c).var ≠ .accept := by
    intro h
    simp [accepts, vcfg, extCfg, ListStage.Cfg.mapLabel] at hacc h
    exact absurd h hacc
  have r := front_halted preF (.inr .hand) (fun _ _ => rfl) wStart (fun _ => [])
    hpre hvar
  refine ⟨j, ⟨frontCfg (vcfg packDown c) wStart (fun _ => []), ?_, ?_, ?_⟩, hj⟩
  · rw [initList_rawSolver]
    exact path_of_runSteps r
  · show TM2.step rawProgram ⟨(vcfg packDown c).l.map Sum.inl, _, _⟩ = none
    rw [l_none_of_halted hph]
    rfl
  · show answerOf ((vcfg packDown c).var, wStart) = false
    simp [answerOf, vcfg, extCfg, ListStage.Cfg.mapLabel]
    simpa [accepts] using hacc

/-! ## A valid query -/

/-- **The whole solver on a valid query**: the validator, the packer with its normalization and
assembly, the handoff, the prepared query machine on the normalized frame and the answer read,
within the clock, with the exact reachability answer. -/
theorem rawSolver_valid {bs : List Bool} {q : Query} (h : Raw.rawQuery bs = some q)
    (hv : Checker.valid q = true) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧
      (result = true ↔ q.system.Reaches (Saturation.configSet q.automaton)
        (Checker.queryConfig q)) := by
  obtain ⟨j, hj, _, hpre⟩ := preflight_valid packDown h hv
  rw [entryCfg_packDown] at hpre
  obtain ⟨jp, hjp, hpk'⟩ := pack_assemble h
  have hpk := runs_dcfg packDown jp (pcfg .start packEntry bs [] noCtr noRec)
  have hpk'' : runSteps packDown.m jp (pcfg .start packEntry bs [] noCtr noRec)
      = some (pcfg .start .hand [] [] noCtr (handE (queryFrame (normStream q).states q.system
        (normStream q).automaton q.letters q.queryState q.stack []))) := hpk'
  rw [hpk''] at hpk
  have r1 : RunsTo preF (j + jp) (Turing.initList (preflight packDown) bs)
      (dcfg packDown (pcfg .start .hand [] [] noCtr (handE (queryFrame (normStream q).states
        q.system (normStream q).automaton q.letters q.queryState q.stack [])))) :=
    RunsTo.trans hpre hpk
  have r2 := front_running preF (.inr .hand) (fun _ _ => rfl) wStart
    (fun _ => []) r1 (by intro h; cases h)
  obtain ⟨j', w', b, hj', hrun, hb⟩ := Normalize.normalized_reaches hv [] wStart
  rw [← normStream_eq_normQuery hv] at hrun
  have r3 := from_hand_run preF (.inr .hand) hrun
  have r := RunsTo.trans r2 r3
  obtain ⟨hc1, hc2⟩ := pack_assemble_le h
  refine ⟨b, _, ⟨⟨none, (if b then .accept else .reject, w'), backStk emptyP
    (Function.update (wska [bitSym b] [] (stateStore q.final) [] [] [] [] [] [] [])
      .key [])⟩, ?_, rfl, ?_⟩,
    total_le _ _ _ _ (1 + j' + 1) hj (hjp.trans hc1) hc2 (by omega), hb⟩
  · rw [initList_rawSolver]
    exact path_of_runSteps r
  · cases b <;> rfl

/-! ## Every raw list -/

/-- **The decision, on every raw list**: within the clock, with exactly `rawReach bs`. -/
theorem rawSolver_decides (bs : List Bool) :
    ∃ result steps, RawReturns rawSolver bs result steps ∧
      steps ≤ rawClock.exponentialBudget bs.length ∧ (result = true ↔ rawReach bs) := by
  cases hc : Clause.clLang bs with
  | false =>
    obtain ⟨steps, hr, hs⟩ := rawSolver_reject hc
    refine ⟨false, steps, hr, ?_, ?_⟩
    · exact hs.trans (by
        have := total_le bs.length 0 (Clause.clBound bs.length) 0 0 le_rfl (by omega) (by omega)
          (by omega)
        omega)
    · simp only [Bool.false_eq_true, false_iff]
      rintro ⟨q, hq, hv, _⟩
      have := (clLang_iff_rawQuery bs).mpr ⟨q, hq, hv⟩
      rw [hc] at this
      cases this
  | true =>
    obtain ⟨q, hq, hv⟩ := (clLang_iff_rawQuery bs).mp hc
    obtain ⟨result, steps, hr, hs, hres⟩ := rawSolver_valid hq hv
    refine ⟨result, steps, hr, hs, hres.trans ?_⟩
    constructor
    · intro hreach; exact ⟨q, hq, hv, hreach⟩
    · rintro ⟨q', hq', _, hreach⟩
      rw [hq] at hq'
      cases hq'
      exact hreach

/-- **`Task.rawSolver`**: one fixed finite TM2 program decides `rawReach` on every raw list within
`2 ^ (1024 * (|bs| + 1))` transitions. -/
theorem task_rawSolver : Task.rawSolver :=
  ⟨rawSolver, rawClock, rawSolver_decides⟩

end Silmaril.Proofs.Computability.Pds.RawSolver

end
