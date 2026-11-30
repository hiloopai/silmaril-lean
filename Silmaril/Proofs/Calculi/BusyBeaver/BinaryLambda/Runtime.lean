module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Runtime.Defs
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
import Silmaril.Calculi.BusyBeaver.BinaryLambda.Thms
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.Defs
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs

open closedPrograms (bitWordsUpTo)
open haltWithin (atNormalForm)

private theorem mem_bitWordsUpTo {bits : List Bool} {n : Nat} :
    bits ∈ bitWordsUpTo n ↔ bits.length ≤ n := by
  induction n generalizing bits with
  | zero => simp [bitWordsUpTo]
  | succ n ih =>
    cases bits with
    | nil => simp [bitWordsUpTo]
    | cons bit bits => cases bit <;> simp [bitWordsUpTo, ih]

theorem mem_closedPrograms {term : Term} {n : Nat} :
    term ∈ closedPrograms n ↔ Closed term ∧ (encode term).length ≤ n := by
  simp only [closedPrograms, Finset.mem_filter, List.mem_toFinset, List.mem_filterMap,
    mem_bitWordsUpTo, decode_eq_some_iff]
  exact ⟨fun ⟨⟨_, size, rfl⟩, closed⟩ => ⟨closed, size⟩,
    fun ⟨closed, size⟩ => ⟨⟨encode term, size, rfl⟩, closed⟩⟩

theorem mem_haltingRuntimes {steps n : Nat} :
    steps ∈ haltingRuntimes n ↔ ∃ term result, term ∈ closedPrograms n ∧
      HaltsIn term steps result := by
  classical
  simp only [haltingRuntimes, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨term, ⟨member, halts⟩, eq⟩
    rw [dite_eq_left halts] at eq
    obtain ⟨result, run⟩ := halts.choose_spec
    exact ⟨term, result, member, eq ▸ run⟩
  · rintro ⟨term, result, member, run⟩
    have halts : Halts term := ⟨steps, result, run⟩
    obtain ⟨_, chosenRun⟩ := halts.choose_spec
    exact ⟨term, ⟨member, halts⟩, (dite_eq_left halts).trans (haltsIn_unique chosenRun run).1⟩

theorem le_busyBeaver {term result : Term} {steps n : Nat}
    (size : (encode term).length ≤ n) (run : HaltsIn term steps result) :
    steps ≤ busyBeaver n :=
  Finset.le_sup (f := id) (mem_haltingRuntimes.mpr
    ⟨term, result, mem_closedPrograms.mpr ⟨run.1, size⟩, run⟩)

theorem busyBeaver_le {n bound : Nat}
    (upper : ∀ term steps result, (encode term).length ≤ n →
      HaltsIn term steps result → steps ≤ bound) : busyBeaver n ≤ bound := by
  apply Finset.sup_le
  intro steps member
  obtain ⟨term, result, member, run⟩ := mem_haltingRuntimes.mp member
  exact upper term steps result (mem_closedPrograms.mp member).2 run

theorem exists_haltsIn_busyBeaver {n : Nat} (hasHalt : (haltingRuntimes n).Nonempty) :
    ∃ term result, term ∈ closedPrograms n ∧ HaltsIn term (busyBeaver n) result := by
  have member : busyBeaver n ∈ haltingRuntimes n := by
    simpa only [busyBeaver, Set.image_id, Finset.mem_coe] using
      Finset.sup_mem_of_nonempty (f := id) hasHalt
  exact mem_haltingRuntimes.mp member

private theorem atNormalForm_eq_some_iff {term result : Term} {steps : Nat} :
    atNormalForm term = some (steps, result) ↔ steps = 0 ∧ HaltsIn term steps result := by
  by_cases h : Closed term ∧ BetaNormal term
  · rw [atNormalForm, ite_eq_left h, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, h.1, rfl, h.2⟩
    · rintro ⟨rfl, _, eq, _⟩
      exact ⟨rfl, Option.some.inj eq⟩
  · rw [atNormalForm, ite_eq_right h]
    constructor
    · intro eq
      cases eq
    · rintro ⟨rfl, closed, eq, normal⟩
      have eq : term = result := Option.some.inj eq
      subst result
      exact (h ⟨closed, normal⟩).elim

theorem haltWithin_eq_some_iff {fuel steps : Nat} {term result : Term} :
    haltWithin fuel term = some (steps, result) ↔ steps ≤ fuel ∧ HaltsIn term steps result := by
  induction fuel generalizing term steps with
  | zero => simp only [haltWithin, atNormalForm_eq_some_iff, Nat.le_zero]
  | succ fuel ih =>
    rw [haltWithin]
    cases step : leftmostStep term with
    | none =>
      rw [atNormalForm_eq_some_iff]
      constructor
      · rintro ⟨rfl, run⟩
        exact ⟨Nat.zero_le _, run⟩
      · rintro ⟨_, run⟩
        refine ⟨?_, run⟩
        cases steps with
        | zero => rfl
        | succ steps => simp [HaltsIn, runFor, step] at run
    | some next =>
      have closed := betaStep_closed (leftmostStep_betaStep step)
      cases steps with
      | zero =>
        constructor
        · cases bounded : haltWithin fuel next with
          | none => simp
          | some pair => obtain ⟨k, t⟩ := pair; simp
        · rintro ⟨_, _, eq, normal⟩
          have eq : term = result := Option.some.inj eq
          subst result
          rw [(leftmostStep_eq_none_iff closed.1).mpr normal] at step
          contradiction
      | succ steps =>
        have unmapped :
            (haltWithin fuel next).map (fun (k, t) => (k + 1, t)) = some (steps + 1, result) ↔
              haltWithin fuel next = some (steps, result) := by
          cases bounded : haltWithin fuel next with
          | none => simp
          | some pair => obtain ⟨k, t⟩ := pair; simp
        rw [unmapped, ih, Nat.succ_le_succ_iff]
        simp only [HaltsIn, runFor, step, Option.bind_some, closed.1, closed.2, true_and]

theorem haltBitsWithin_eq_some_iff {fuel steps : Nat} {bits : List Bool} {result : Term} :
    haltBitsWithin fuel bits = some (steps, result) ↔
      ∃ term, decode bits = some term ∧ steps ≤ fuel ∧ HaltsIn term steps result := by
  cases decoded : decode bits with
  | none => simp [haltBitsWithin, decoded]
  | some term => simp [haltBitsWithin, decoded, haltWithin_eq_some_iff]

theorem haltBitsWithin_of_busyBeaver_le_iff {n fuel : Nat} {bits : List Bool}
    (size : bits.length ≤ n) (budget : busyBeaver n ≤ fuel) :
    (haltBitsWithin fuel bits).isSome = true ↔
      ∃ term, decode bits = some term ∧ Halts term := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨steps, result⟩, found⟩
    obtain ⟨term, decoded, _, run⟩ := haltBitsWithin_eq_some_iff.mp found
    exact ⟨term, decoded, steps, result, run⟩
  · rintro ⟨term, decoded, steps, result, run⟩
    have termSize : (encode term).length ≤ n := decode_eq_some_iff.mp decoded ▸ size
    exact ⟨(steps, result), haltBitsWithin_eq_some_iff.mpr
      ⟨term, decoded, (le_busyBeaver termSize run).trans budget, run⟩⟩

private theorem no_closedPrograms_at_three : ∀ term ∈ closedPrograms 3, False := by
  decide +kernel

private theorem identity_mem_closedPrograms {n : Nat} (size : 4 ≤ n) :
    PaperExamples.identity ∈ closedPrograms n :=
  mem_closedPrograms.mpr ⟨by decide, size⟩

theorem exists_closedProgram_iff {n : Nat} : (closedPrograms n).Nonempty ↔ 4 ≤ n := by
  constructor
  · rintro ⟨term, member⟩
    obtain ⟨closed, size⟩ := mem_closedPrograms.mp member
    by_contra! small
    exact no_closedPrograms_at_three term (mem_closedPrograms.mpr ⟨closed, by omega⟩)
  · intro size
    exact ⟨PaperExamples.identity, identity_mem_closedPrograms size⟩

theorem busyBeaver_attained_iff {n : Nat} :
    (∃ term result, term ∈ closedPrograms n ∧ HaltsIn term (busyBeaver n) result) ↔ 4 ≤ n := by
  constructor
  · rintro ⟨term, _, member, _⟩
    exact exists_closedProgram_iff.mp ⟨term, member⟩
  · intro size
    exact exists_haltsIn_busyBeaver
      ⟨0, mem_haltingRuntimes.mpr ⟨PaperExamples.identity, PaperExamples.identity,
        identity_mem_closedPrograms size, by decide +kernel⟩⟩

theorem busyBeaver_attained_by_bits_iff {n : Nat} :
    (∃ bits result, bits.length ≤ n ∧
      haltBitsWithin (busyBeaver n) bits = some (busyBeaver n, result)) ↔ 4 ≤ n := by
  rw [← busyBeaver_attained_iff]
  constructor
  · rintro ⟨bits, result, size, found⟩
    obtain ⟨term, decoded, _, run⟩ := haltBitsWithin_eq_some_iff.mp found
    have termSize : (encode term).length ≤ n := decode_eq_some_iff.mp decoded ▸ size
    exact ⟨term, result, mem_closedPrograms.mpr ⟨run.1, termSize⟩, run⟩
  · rintro ⟨term, result, member, run⟩
    exact ⟨encode term, result, (mem_closedPrograms.mp member).2,
      haltBitsWithin_eq_some_iff.mpr ⟨term, decode_encode term, le_rfl, run⟩⟩

private theorem all_closedPrograms_at_nine_normal :
    ∀ term ∈ closedPrograms 9, HaltsIn term 0 term := by
  decide +kernel

theorem busyBeaver_eq_zero_of_lt_ten {n : Nat} (size : n < 10) : busyBeaver n = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply busyBeaver_le
  intro term steps result termSize run
  have member : term ∈ closedPrograms 9 := mem_closedPrograms.mpr ⟨run.1, by omega⟩
  exact (haltsIn_unique run (all_closedPrograms_at_nine_normal term member)).1.le

private theorem all_closedPrograms_at_ten_halt :
    ∀ term ∈ closedPrograms 10, (haltWithin 1 term).isSome = true := by
  decide +kernel

theorem busyBeaver_ten : busyBeaver 10 = 1 := by
  apply Nat.le_antisymm
  · apply busyBeaver_le
    intro term steps result size run
    have member : term ∈ closedPrograms 10 := mem_closedPrograms.mpr ⟨run.1, size⟩
    obtain ⟨⟨steps', result'⟩, found⟩ := Option.isSome_iff_exists.mp
      (all_closedPrograms_at_ten_halt term member)
    obtain ⟨bound, run'⟩ := haltWithin_eq_some_iff.mp found
    exact (haltsIn_unique run run').1 ▸ bound
  · exact le_busyBeaver (term := .lam (.app (.lam (.var 0)) (.var 0)))
      (result := PaperExamples.identity) (by decide) (by decide +kernel)

theorem two_le_busyBeaver_fourteen : 2 ≤ busyBeaver 14 :=
  le_busyBeaver (term := .app PaperExamples.selfApply PaperExamples.identity)
    (result := PaperExamples.identity) (by decide) (by decide +kernel)

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Proofs
