module

public import Silmaril.Computability.FiniteSpectrum.Nondeterministic.Defs
import Silmaril.Computability.FiniteSpectrum.CertificateBounds.Thms
import Silmaril.Computability.FiniteSpectrum.Verifier.Preparation.Thms
import Silmaril.Computability.FiniteSpectrum.Verifier.Thms

public section

namespace Silmaril.Computability.FiniteSpectrum.Nondeterministic.Proofs

open CertificateBounds Logic.FirstOrder.FiniteModelCheck
open Verifier (Run parseSize blockSum arities)

variable {σ : Signature} {φ : σ.language.Sentence} {input : List Bool}

theorem prepare_value (σ : Signature) (input : List Bool) :
    (prepare σ input).value = (decodeSize input).map (positionCount σ) := by
  simp only [prepare, Run.bind, Verifier.parseSize_value]
  cases decodeSize input <;> simp [Verifier.tableSize_value]

private theorem guessPath_data {count : Nat} {first last : GuessState}
    (path : GuessPath count first last) :
    first.remaining = count + last.remaining ∧
      ∃ bits : List Bool, bits.length = count ∧ last.suffix = bits ++ first.suffix := by
  induction path with
  | nil state => exact ⟨by simp, [], rfl, rfl⟩
  | cons head _ ih =>
    cases head with
    | write remaining suffix bit =>
      obtain ⟨hcount, bits, hlen, hbits⟩ := ih
      refine ⟨by dsimp at *; omega, bits ++ [bit], by simp [hlen], ?_⟩
      simpa [List.append_assoc] using hbits

private theorem writesPrefix (bits suffix : List Bool) (remaining : Nat) :
    GuessPath bits.length ⟨bits.length + remaining, suffix⟩
      ⟨remaining, bits ++ suffix⟩ := by
  induction bits using List.reverseRecOn generalizing suffix with
  | nil => simpa using GuessPath.nil ⟨remaining, suffix⟩
  | append_singleton bits bit ih =>
    rw [List.length_append, List.length_singleton, Nat.add_right_comm]
    exact .cons (.write _ _ bit) (by simpa [List.append_assoc] using ih (bit :: suffix))

theorem guessPath_iff {count : Nat} {first last : GuessState} :
    GuessPath count first last ↔
      first.remaining = count + last.remaining ∧
        ∃ bits : List Bool, bits.length = count ∧ last.suffix = bits ++ first.suffix := by
  refine ⟨guessPath_data, ?_⟩
  obtain ⟨i, written⟩ := first
  obtain ⟨j, certificate⟩ := last
  rintro ⟨hi, bits, rfl, rfl⟩
  change i = bits.length + j at hi
  subst i
  exact writesPrefix bits written j

theorem guessPath_can_finish {count : Nat} {first last : GuessState}
    (path : GuessPath count first last) :
    ∃ certificate, GuessPath last.remaining last ⟨0, certificate⟩ ∧
      count + last.remaining = first.remaining := by
  let bits := List.replicate last.remaining false
  exact ⟨bits ++ last.suffix, guessPath_iff.mpr ⟨by simp, bits, by simp [bits], rfl⟩,
    (guessPath_data path).1.symm⟩

theorem branch_of_certificate {n : Nat} (hn : decodeSize input = some n)
    {certificate : List Bool} (hlen : certificate.length = positionCount σ n) :
    ∃ run, Branch φ input run ∧ run.value = (Verifier.verify φ input certificate).value := by
  have hp : (prepare σ input).value = some certificate.length := by
    simp [prepare_value, hn, hlen]
  have path : GuessPath certificate.length ⟨certificate.length, []⟩ ⟨0, certificate⟩ :=
    guessPath_iff.mpr ⟨by simp, certificate, rfl, by simp⟩
  exact ⟨_, .check hp path, rfl⟩

theorem branch_total (φ : σ.language.Sentence) (input : List Bool) :
    ∃ run, Branch φ input run := by
  cases hn : decodeSize input with
  | none => exact ⟨_, .reject (by simp [prepare_value, hn])⟩
  | some n =>
    obtain ⟨run, h, _⟩ := branch_of_certificate (φ := φ) hn
      (certificate := List.replicate (positionCount σ n) false) (by simp)
    exact ⟨run, h⟩

theorem branch_malformed {run : Run Bool} (hn : decodeSize input = none)
    (h : Branch φ input run) : run.value = false := by
  cases h with
  | reject => rfl
  | check hp _ => simp [prepare_value, hn] at hp

theorem accepts_iff (φ : σ.language.Sentence) (input : List Bool) :
    Accepts φ input ↔ input ∈ binarySpectrum φ := by
  constructor
  · rintro ⟨run, branch, h⟩
    cases branch with
    | reject => cases h
    | @check _ _ certificate _ _ =>
      exact (Verifier.mem_binarySpectrum_iff φ input).mpr ⟨certificate, h⟩
  · intro h
    obtain ⟨certificate, hv⟩ := (Verifier.mem_binarySpectrum_iff φ input).mp h
    obtain ⟨n, hn, hlen, _⟩ := (Verifier.verify_eq_true_iff φ input certificate).mp hv
    obtain ⟨run, branch, hr⟩ := branch_of_certificate (φ := φ) hn hlen
    exact ⟨run, branch, hr.trans hv⟩

private theorem prepare_resources (φ : σ.language.Sentence) (input certificate : List Bool) :
    (prepare σ input).steps ≤ (Verifier.verify φ input certificate).steps ∧
      (prepare σ input).peak ≤ (Verifier.verify φ input certificate).peak := by
  cases hp : (parseSize input).value with
  | none => simp [prepare, Verifier.verify, Run.bind, hp]
  | some n =>
    simp only [prepare, Verifier.verify, Run.bind, hp, Nat.add_zero, Nat.max_zero]
    exact ⟨Nat.add_le_add_left (Nat.le_add_right ..) _,
      max_le_max_left _ (le_max_left _ _)⟩

private theorem prepare_length_le_peak {length : Nat}
    (h : (prepare σ input).value = some length) : length ≤ (prepare σ input).peak := by
  cases hp : (parseSize input).value with
  | none => simp [prepare, Run.bind, hp] at h
  | some n =>
    simp only [prepare, Run.bind, hp, Option.some.injEq] at h
    simp only [prepare, Run.bind, hp, Nat.max_zero]
    rw [← h]
    apply le_trans _ (le_max_right _ _)
    cases hs : arities σ with
    | nil => simp [blockSum]
    | cons a as =>
      simp only [blockSum, Run.bind]
      exact (le_max_right _ _).trans (le_max_right _ _)

theorem branch_word_bound {run : Run Bool} (h : Branch φ input run) :
    max input.length run.peak < 2 ^ Verifier.wordWidth σ input.length := by
  cases h with
  | reject =>
    have hp := (prepare_resources φ input []).2
    simp only [Run.bind, Nat.max_zero]
    exact (max_le_max_left _ hp).trans_lt (Verifier.verify_word_bound φ input [])
  | @check length _ certificate hn _ =>
    have hp := (prepare_resources φ input certificate).2
    have hl := (prepare_length_le_peak hn).trans hp
    simp only [Run.bind, Run.charge]
    exact (max_le_max_left _ (max_le hp (max_le hl le_rfl))).trans_lt
      (Verifier.verify_word_bound φ input certificate)

theorem branch_time_bound {run : Run Bool} (h : Branch φ input run) :
    run.steps ≤ timeBound φ input.length := by
  let power := 2 ^ ((maxArity σ + quantifierDepth φ + 1) * input.length)
  let budget := (Verifier.layoutWork σ + 16) *
    (1 + (σ.symbols + 1) * (2 * formulaNodes φ + 1)) * power
  have hv (certificate : List Bool) : (Verifier.verify φ input certificate).steps ≤ budget :=
    Verifier.verify_steps_binary φ input certificate
  have htime : timeBound φ input.length = budget + budget + 4 * (σ.symbols * power) +
      3 * power := by
    simp [timeBound, budget, power, Nat.add_mul, Nat.mul_assoc, Nat.two_mul]
  have hpower : 1 ≤ power := Nat.two_pow_pos _
  rw [htime]
  cases h with
  | reject =>
    have hp := (prepare_resources φ input []).1.trans (hv [])
    change (prepare σ input).steps + 1 ≤ _
    omega
  | @check length writes certificate hp path =>
    have hn : ∃ n, decodeSize input = some n ∧ positionCount σ n = length :=
      Option.map_eq_some_iff.mp ((prepare_value σ input).symm.trans hp)
    obtain ⟨n, hn, rfl⟩ := hn
    have hw : writes = positionCount σ n := by simpa using (guessPath_data path).1.symm
    have he : 2 ^ (maxArity σ * input.length) ≤ power :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
    have hwrite := (positionCount_le_binary hn σ).trans (Nat.mul_le_mul_left σ.symbols he)
    have hprep := (prepare_resources φ input certificate).1.trans (hv certificate)
    have hverify := hv certificate
    change (prepare σ input).steps + (1 + guessWork writes +
      (Verifier.verify φ input certificate).steps) ≤ _
    unfold guessWork
    omega

end Silmaril.Computability.FiniteSpectrum.Nondeterministic.Proofs
