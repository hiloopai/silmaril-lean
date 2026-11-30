module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs
import Silmaril.Computability.FiniteSpectrum.CertificateBounds.Thms
import Silmaril.Logic.FirstOrder.FiniteModelCheck.Thms
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Evaluation
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Layout
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Scans

public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier.Proofs

open CertificateBounds Logic.FirstOrder.FiniteModelCheck FirstOrder.Language

variable {σ : Signature}

theorem verify_value (φ : σ.language.Sentence) (input certificate : List Bool) :
    (verify φ input certificate).value =
      ((decodeSize input).map fun n => checkCertificate φ n certificate).getD false := by
  simp only [verify, Run.bind, parseSize_value]
  cases hd : decodeSize input with
  | none => rfl
  | some n =>
    simp only [tableSize_value, exactLength_value, Option.map_some, Option.getD_some]
    by_cases h : certificate.length = positionCount σ n
    · simp only [h, beq_self_eq_true, ite_true, Run.charge, checkCertificate]
      exact eval_value certificate h φ Fin.elim0
    · simp [checkCertificate, h]

theorem verify_eq_true_iff (φ : σ.language.Sentence) (input certificate : List Bool) :
    (verify φ input certificate).value = true ↔
      ∃ n, decodeSize input = some n ∧ ∃ hlen : certificate.length = positionCount σ n,
        @Sentence.Realize _ _ (tableOfBits σ n certificate hlen).toStructure φ := by
  rw [verify_value]
  cases hn : decodeSize input with
  | none => simp
  | some n =>
    simp only [Option.map_some, Option.getD_some, Option.some.injEq, exists_eq_left']
    by_cases hlen : certificate.length = positionCount σ n
    · simp [checkCertificate, hlen, evalSentence_eq_true_iff]
    · simp [checkCertificate, hlen]

theorem mem_binarySpectrum_iff (φ : σ.language.Sentence) (input : List Bool) :
    input ∈ binarySpectrum φ ↔ ∃ certificate, (verify φ input certificate).value = true := by
  constructor
  · intro h
    obtain ⟨n, bits, hn, _, hc⟩ := (mem_binarySpectrum_iff_exists_certificate φ input).mp h
    exact ⟨bits, by simp [verify_value, hn, hc]⟩
  · rintro ⟨bits, hb⟩
    rw [verify_value] at hb
    cases hn : decodeSize input with
    | none => simp [hn] at hb
    | some n =>
      have hc : checkCertificate φ n bits = true := by simpa [hn] using hb
      exact (mem_binarySpectrum_iff_exists_certificate φ input).mpr
        ⟨n, bits, hn, (checkCertificate_length hc).le.trans (positionCount_le_binary hn σ), hc⟩

theorem verify_steps_budget (φ : σ.language.Sentence) (input certificate : List Bool)
    {n : Nat} (hn : decodeSize input = some n) :
    (verify φ input certificate).steps ≤
      (layoutWork σ + 16) * operationBudget φ n input.length := by
  let t := positionCount σ n + 1
  let v := formulaVisits n φ
  let c := layoutWork σ + 16
  have ht : 1 ≤ t := Nat.succ_pos _
  have hp := parseSize_steps input
  have hl := blockSum_steps n (arities σ) _ (arities_bound σ)
  have hls : (blockSum n (arities σ)).steps + 8 ≤ layoutWork σ := by
    rw [show (arities σ).length = σ.symbols by simp [arities]] at hl
    unfold layoutWork
    omega
  have hs : (exactLength (positionCount σ n) certificate).steps ≤ 8 * t :=
    (exactLength_resource _ _).1
  have ha : layoutWork σ + 8 * t ≤ c * t := by
    have h := Nat.mul_le_mul_left (layoutWork σ) ht
    simp only [Nat.mul_one] at h
    dsimp only [c]
    rw [Nat.add_mul]
    omega
  have he := eval_steps (σ := σ) certificate φ (Fin.elim0 : Fin 0 → Fin n)
  have he' : (Verifier.eval n certificate φ Fin.elim0).steps ≤ c * t * v :=
    (Nat.le_add_right ..).trans (he.trans (Nat.mul_le_mul_right v ha))
  have hm : 8 * (input.length + 1) ≤ c * (input.length + 1) :=
    Nat.mul_le_mul_right _ (by dsimp [c]; omega)
  have hv : c * t * v ≤ c * t * (2 * v) := Nat.mul_le_mul_left _ (by omega)
  simp only [verify, Run.bind, parseSize_value, hn, tableSize_value]
  change _ ≤ c * (input.length + 1 + t * (2 * v + 1))
  calc
    _ ≤ c * (input.length + 1) + c * t * (2 * v) + c * t := by
      split <;> simp only [Run.charge] <;> omega
    _ = _ := by simp only [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.add_assoc]

private theorem succ_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

theorem verify_word_bound (φ : σ.language.Sentence) (input certificate : List Bool) :
    max input.length (verify φ input certificate).peak < 2 ^ wordWidth σ input.length := by
  let m := input.length
  let w := wordWidth σ m
  have hwidth : m < w := by
    dsimp [w, wordWidth]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : 2 ^ m < 2 ^ w := Nat.pow_lt_pow_right (by decide) hwidth
  have hsmall : 2 < 2 ^ w := by
    have hw : 2 ≤ w := by dsimp [w, wordWidth]; omega
    exact (show 2 < 2 ^ 2 by decide).trans_le (Nat.pow_le_pow_right (by decide) hw)
  refine max_lt ((Nat.lt_succ_self _).trans_le (succ_le_two_pow m) |>.trans hpow) ?_
  have hp := parseSize_peak input
  cases hn : decodeSize input with
  | none =>
    simp only [verify, Run.bind, parseSize_value, hn]
    exact max_lt ((hp.trans (by rw [hn]; decide)).trans_lt hsmall)
      (Nat.zero_lt_of_lt hsmall)
  | some n =>
    have hn' := (decodeSize_bounds hn).1
    have hsize : positionCount σ n < 2 ^ w := by
      calc
        positionCount σ n ≤ σ.symbols * 2 ^ (maxArity σ * m) := positionCount_le_binary hn σ
        _ ≤ 2 ^ σ.symbols * 2 ^ (maxArity σ * m) :=
          Nat.mul_le_mul_right _ ((Nat.le_succ _).trans (succ_le_two_pow _))
        _ = 2 ^ (σ.symbols + maxArity σ * m) := by rw [pow_add]
        _ < 2 ^ w := by
          apply Nat.pow_lt_pow_right (by decide)
          dsimp [w, wordWidth]
          rw [Nat.add_mul, Nat.one_mul]
          omega
    have hnw := (decodeSize_bounds hn).2.trans hpow
    have hb : max n (positionCount σ n) < 2 ^ w := max_lt hnw hsize
    have hp' : (parseSize input).peak < 2 ^ w :=
      hp.trans_lt (by rw [hn]; exact max_lt hsmall hnw)
    simp only [verify, Run.bind, parseSize_value, hn, tableSize_value]
    refine max_lt hp' (max_lt ?_ (max_lt ?_ ?_))
    · exact (blockSum_peak hn' _).trans_lt (by rw [tableSize_value]; exact hb)
    · exact (exactLength_resource _ _).2.trans_lt hsize
    · split
      · exact max_lt (Nat.zero_lt_of_lt hsmall) ((eval_peak hn' _ _ _).trans_lt hb)
      · exact Nat.zero_lt_of_lt hsmall

theorem verify_steps_binary (φ : σ.language.Sentence) (input certificate : List Bool) :
    (verify φ input certificate).steps ≤
      (layoutWork σ + 16) * (1 + (σ.symbols + 1) * (2 * formulaNodes φ + 1)) *
        2 ^ ((maxArity σ + quantifierDepth φ + 1) * input.length) := by
  cases hn : decodeSize input with
  | none =>
    have hparse : (parseSize input).steps = 8 := by
      cases input with
      | nil => rfl
      | cons b rest => cases b with
        | false => rfl
        | true => simp [decodeSize] at hn
    simp only [verify, Run.bind, parseSize_value, hn, hparse]
    have h : 16 ≤ layoutWork σ + 16 := Nat.le_add_left ..
    exact h.trans ((Nat.le_mul_of_pos_right _ (by omega)).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  | some n =>
    rw [Nat.mul_assoc]
    exact (verify_steps_budget φ input certificate hn).trans
      (Nat.mul_le_mul_left _ (operationBudget_le_binary φ hn))

end Silmaril.Computability.FiniteSpectrum.Verifier.Proofs
