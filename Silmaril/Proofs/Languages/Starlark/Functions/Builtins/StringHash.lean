module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms
import Silmaril.Languages.Starlark.Lists.Fnv32.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
open Silmaril.Languages.Starlark.Functions.Builtins
open StringHash

private theorem step_congr (word seed code : Int) (same : word % modulus = seed % modulus) :
    (31 * word + code) % modulus = (31 * seed + code) % modulus := by
  rw [Int.add_emod (31 * word), Int.add_emod (31 * seed),
    Int.mul_emod 31 word, Int.mul_emod 31 seed, same]

theorem scan_remainder {cursor : RuneCursor} {seed polynomial : Int} (read : Polynomial cursor seed polynomial)
    (word : Int) (same : word % modulus = seed % modulus) : scan cursor word = polynomial % modulus := by
  induction read generalizing word with
  | done ended => rw [scan, (runeSteps_iff ..).mp ended]; exact same
  | next step _ ih =>
    rw [scan, (runeSteps_iff ..).mp step]
    exact ih _ (by rw [Int.emod_emod]; exact step_congr _ _ _ same)

theorem polynomial_exists (cursor : RuneCursor) (seed : Int) : ∃ polynomial, Polynomial cursor seed polynomial := by
  cases read : cursor.advance with
  | none => exact ⟨seed, .done ((runeSteps_iff ..).mpr read)⟩
  | some step =>
    obtain ⟨rune, rest⟩ := step
    obtain ⟨result, found⟩ := polynomial_exists rest (31 * seed + rune.toNat)
    exact ⟨result, .next ((runeSteps_iff ..).mpr read) found⟩
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases read

theorem represents_iff (polynomial result : Int) : Represents polynomial result ↔ signed (polynomial % modulus) = result := by
  unfold Represents signed modulus
  split <;> omega

private theorem noBinaryOfText {value : Value} {bytes : Array UInt8}
    (text : value.stringBytes? = some bytes) : value.bytes? = none := by
  cases value <;> simp_all [Value.stringBytes?, Value.bytes?]

theorem hashes_iff (state : State) (value : Value) (out : Outcome Value) :
    Hashes state value out ↔ hashAt value state = out := by
  constructor
  · intro ran
    cases ran with
    | type notBytes notText => simp only [hashAt, hashResult, notBytes, notText]; rfl
    | binary payload => simp only [hashAt, hashResult, Value.bytes?, binaryHash, Fnv32.word_toNat]; rfl
    | text classified read signedWord =>
      simp only [hashAt, hashResult, noBinaryOfText classified, classified, StringHash.bytes,
        scan_remainder read 0 rfl, (represents_iff ..).mp signedWord]
      rfl
  · rintro rfl
    cases binary : value.bytes? with
    | some payload =>
      have exactValue : value = .bytes payload := by cases value <;> simp_all [Value.bytes?]
      subst value
      simp only [hashAt, hashResult, Value.bytes?, binaryHash, Fnv32.word_toNat]
      exact .binary payload
    | none =>
      cases classified : value.stringBytes? with
      | none =>
        simp only [hashAt, hashResult, binary, classified]
        exact .type binary classified
      | some bytes =>
        obtain ⟨polynomial, read⟩ := polynomial_exists ⟨⟨bytes⟩, 0⟩ 0
        simp only [hashAt, hashResult, binary, classified, StringHash.bytes, scan_remainder read 0 rfl]
        exact Hashes.text classified read ((represents_iff ..).mpr rfl)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
