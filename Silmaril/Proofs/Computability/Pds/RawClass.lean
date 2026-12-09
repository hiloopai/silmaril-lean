module

public import Silmaril.Computability.Pds.RawClass.Defs
public import Silmaril.Computability.Pds.Represent.Thms
public import Silmaril.Computability.Pds.Stage.Thms
public import Silmaril.Computability.Pds.Raw.Thms
public import Silmaril.Computability.Pds.Checker.Thms

public section

namespace Silmaril.Proofs.Computability.Pds.RawClass

open Silmaril.Computability
open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Represent
open Silmaril.Computability.Pds.RawClass
open Silmaril.Computability.UniformHaltingClock

/-- An exact `Stage.runSteps` run is a `Program.Path` of the same length. -/
theorem path_of_runSteps {p : Program} :
    ∀ {k : Nat} {c c' : p.tm.Cfg}, Stage.runSteps p.tm.m k c = some c' → p.Path k c c'
  | 0, c, c', h => by
    cases (Option.some.inj h : c = c')
    exact .nil _
  | k + 1, c, c', h => by
    change (Turing.TM2.step p.tm.m c).bind (Stage.runSteps p.tm.m k) = some c' at h
    cases hs : Turing.TM2.step p.tm.m c with
    | none => rw [hs] at h; cases h
    | some d =>
      rw [hs] at h
      exact .cons hs (path_of_runSteps h)

theorem bitProgram_decides (bs : List Bool) :
    ∃ result steps, RawReturns bitProgram bs result steps ∧ steps ≤ bs.length + 2 ∧
      (result = true ↔ unaryHead bs) := by
  obtain ⟨k, c, hk, hrun, hhalt, hacc⟩ := Stage.bitReader_steps_le bs []
  refine ⟨bitProgram.answer c.var, k, ⟨c, ?_, hhalt, rfl⟩, hk, hacc⟩
  have start : Turing.initList bitProgram.tm (bs.map bitProgram.inputSymbol) =
      Stage.bitCfg .start .first bs [] := by
    rw [← Stage.initList_eq]
    exact congrArg (Turing.initList Stage.bitReader) (List.map_id bs)
  rw [start]
  exact path_of_runSteps hrun

theorem unaryHead_polynomial : HasRawTimeDecider .polynomial unaryHead := by
  refine ⟨bitProgram, ⟨2, by decide, 1⟩, fun bs => ?_⟩
  obtain ⟨result, steps, returns, within, correct⟩ := bitProgram_decides bs
  refine ⟨result, steps, returns, ?_, correct⟩
  simp only [ClockKind.budget, PolynomialClock.budget, Nat.pow_one]
  omega

theorem unaryHead_exponential : HasRawTimeDecider .exponential unaryHead := by
  refine ⟨bitProgram, ⟨1, by decide, 1⟩, fun bs => ?_⟩
  obtain ⟨result, steps, returns, within, correct⟩ := bitProgram_decides bs
  refine ⟨result, steps, returns, ?_, correct⟩
  simp only [ClockKind.budget, PolynomialClock.exponentialBudget, PolynomialClock.budget,
    Nat.pow_one, Nat.one_mul]
  have := Nat.lt_two_pow_self (n := bs.length)
  rw [Nat.pow_succ]
  omega

theorem rawReach_iff_checker (bs : List Bool) :
    rawReach bs ↔ ∃ ts, Machine.bitsToken bs = some ts ∧ Checker.decideEncodedReach ts = true := by
  simp only [rawReach, Raw.rawQuery, Checker.decideEncodedReach_eq_true_iff]
  constructor
  · rintro ⟨q, hq, hv, hr⟩
    cases h : Machine.bitsToken bs with
    | none => simp [h] at hq
    | some ts => exact ⟨ts, rfl, q, by simpa [h] using hq, hv, hr⟩
  · rintro ⟨ts, hts, q, hq, hv, hr⟩
    exact ⟨q, by simp [hts, hq], hv, hr⟩

theorem rawReach_encQuery (q : Encode.Query) :
    rawReach (Machine.tokensBits (Encode.encQuery q)) ↔
      Checker.valid q = true ∧
        q.system.Reaches (Saturation.configSet q.automaton) (Checker.queryConfig q) := by
  simp [rawReach, Raw.rawQuery_encQuery]

end Silmaril.Proofs.Computability.Pds.RawClass

end
