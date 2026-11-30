module

public import Silmaril.Computability.FiniteSpectrum.CertificateBounds.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Silmaril.Logic.FirstOrder.FiniteModelCheck.Thms

public section

namespace Silmaril.Computability.FiniteSpectrum.CertificateBounds.Proofs

open Logic.FirstOrder.FiniteModelCheck

private theorem bitDigit_lt_two (b : Bool) : b.toNat < 2 := by cases b <;> decide

private theorem digitToBit_toNat (d : Nat) (h : d < 2) : (d != 0).toNat = d := by
  have hd : d = 0 ∨ d = 1 := by omega
  rcases hd with rfl | rfl <;> rfl

private theorem leadingOne_of_encodeSize {n : Nat} (hn : 0 < n) :
    ∃ bits, encodeSize n = true :: bits := by
  have hnonempty : (Nat.digits 2 n).reverse ≠ [] := by
    simpa using (Nat.digits_ne_nil_iff_ne_zero.mpr (Nat.ne_of_gt hn) :
      Nat.digits 2 n ≠ [])
  have hhead : (Nat.digits 2 n).reverse.head hnonempty ≠ 0 := by
    simpa using Nat.getLast_digit_ne_zero 2 (Nat.ne_of_gt hn)
  have hbit : ((Nat.digits 2 n).reverse.head hnonempty != 0) = true :=
    bne_iff_ne.mpr hhead
  refine ⟨((Nat.digits 2 n).reverse.tail.map fun d => d != 0), ?_⟩
  rw [encodeSize, ← List.map_reverse]
  nth_rw 1 [← List.cons_head_tail hnonempty]
  rw [List.map_cons, hbit]

theorem decodeSize_encodeSize {n : Nat} (hn : 0 < n) :
    decodeSize (encodeSize n) = some n := by
  obtain ⟨bits, hbits⟩ := leadingOne_of_encodeSize hn
  have hmap : (encodeSize n).reverse.map Bool.toNat = Nat.digits 2 n := by
    simp only [encodeSize, List.reverse_reverse, List.map_map]
    conv_rhs => rw [← List.map_id (Nat.digits 2 n)]
    apply List.map_congr_left
    intro d hd
    exact digitToBit_toNat d (Nat.digits_lt_base (by decide) hd)
  rw [hbits] at hmap ⊢
  rw [decodeSize, hmap, Nat.ofDigits_digits]

theorem decodeSize_bounds {x : List Bool} {n : Nat} (h : decodeSize x = some n) :
    0 < n ∧ n < 2 ^ x.length := by
  cases x with
  | nil => simp [decodeSize] at h
  | cons b bits =>
    cases b with
    | false => simp [decodeSize] at h
    | true =>
      simp only [decodeSize, Option.some.injEq] at h
      subst n
      constructor
      · rw [List.reverse_cons, List.map_append, Nat.ofDigits_append]
        simp only [List.map_cons, List.map_nil, Nat.ofDigits_singleton]
        simp [Bool.toNat]
      · have hbound := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 2)
          (l := (true :: bits).reverse.map Bool.toNat) (by
            intro d hd
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
            exact bitDigit_lt_two b)
        simpa only [List.length_map, List.length_reverse] using hbound

theorem decodeSize_eq_some_iff {x : List Bool} {n : Nat} :
    decodeSize x = some n ↔ 0 < n ∧ encodeSize n = x := by
  refine ⟨?_, fun ⟨hn, hx⟩ => hx ▸ decodeSize_encodeSize hn⟩
  intro h
  refine ⟨(decodeSize_bounds h).1, ?_⟩
  cases x with
  | nil => simp [decodeSize] at h
  | cons b bits =>
    cases b with
    | false => simp [decodeSize] at h
    | true =>
      simp only [decodeSize, Option.some.injEq] at h
      subst n
      rw [encodeSize, Nat.digits_ofDigits 2 (by decide)]
      · simp [List.map_map, Function.comp_def]
      · intro d hd
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hd
        exact bitDigit_lt_two b
      · intro hne
        rw [List.getLast_map hne, List.getLast_reverse]
        simp

theorem positionCount_le (σ : Signature) (n : Nat) :
    positionCount σ n ≤ σ.symbols * (n + 1) ^ maxArity σ := by
  unfold positionCount
  calc
    _ ≤ ∑ _ : Fin σ.symbols, (n + 1) ^ maxArity σ := by
      apply Finset.sum_le_sum
      intro r hr
      exact (Nat.pow_le_pow_left (Nat.le_succ n) _).trans
        (Nat.pow_le_pow_right (Nat.zero_lt_succ n) (Finset.le_sup (f := σ.arity) hr))
    _ = _ := by simp

theorem positionCount_le_binary {x : List Bool} {n : Nat}
    (h : decodeSize x = some n) (σ : Signature) :
    positionCount σ n ≤ σ.symbols * 2 ^ (maxArity σ * x.length) := by
  rw [Nat.mul_comm (maxArity σ), pow_mul]
  exact (positionCount_le σ n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (decodeSize_bounds h).2 _))

theorem checkCertificate_length {σ : Signature} {φ : σ.language.Sentence}
    {n : Nat} {bits : List Bool} (h : checkCertificate φ n bits = true) :
    bits.length = positionCount σ n := by
  by_contra hlen
  simp [checkCertificate, hlen] at h

theorem mem_binarySpectrum_iff_exists_certificate {σ : Signature}
    (φ : σ.language.Sentence) (x : List Bool) :
    x ∈ binarySpectrum φ ↔
      ∃ (n : Nat) (bits : List Bool), decodeSize x = some n ∧
        bits.length ≤ σ.symbols * 2 ^ (maxArity σ * x.length) ∧
        checkCertificate φ n bits = true := by
  constructor
  · rintro ⟨n, hn, hspec⟩
    have hdec := (spectrumDecide_eq_true_iff φ n).mpr hspec
    simp only [spectrumDecide, Bool.and_eq_true, List.any_eq_true] at hdec
    obtain ⟨table, _, htable⟩ := hdec.2
    let bits := List.ofFn (fun i => table ((positionEquiv σ n).symm i))
    have hlen : bits.length = positionCount σ n := List.length_ofFn
    refine ⟨n, bits, hn, hlen.le.trans (positionCount_le_binary hn σ), ?_⟩
    have hread : tableOfBits σ n bits hlen = table := by
      funext pos
      simp [tableOfBits, bits]
    simpa [checkCertificate, hlen, hread] using htable
  · rintro ⟨n, bits, hn, _, hcheck⟩
    have hlen := checkCertificate_length hcheck
    have heval : evalSentence (tableOfBits σ n bits hlen) φ = true := by
      simpa only [checkCertificate, dite_eq_left hlen] using hcheck
    exact ⟨n, hn, (decodeSize_bounds hn).1, (tableOfBits σ n bits hlen).toStructure,
      (evalSentence_eq_true_iff _ _).mp heval⟩

theorem formulaVisits_le {L : FirstOrder.Language} {α : Type*} {k : Nat}
    (φ : L.BoundedFormula α k) (n : Nat) :
    formulaVisits n φ ≤ formulaNodes φ * (n + 1) ^ quantifierDepth φ := by
  induction φ with
  | falsum | equal | rel => simp [formulaVisits, formulaNodes, quantifierDepth]
  | imp p q hp hq =>
    let b := n + 1
    let e := max (quantifierDepth p) (quantifierDepth q)
    have hh : 1 ≤ b ^ e := Nat.one_le_pow e b (by omega)
    have hleft : b ^ quantifierDepth p ≤ b ^ e :=
      Nat.pow_le_pow_right (by omega) (le_max_left ..)
    have hright : b ^ quantifierDepth q ≤ b ^ e :=
      Nat.pow_le_pow_right (by omega) (le_max_right ..)
    change 1 + formulaVisits n p + formulaVisits n q ≤ (1 + formulaNodes p + formulaNodes q) * b ^ e
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add hh (hp.trans (Nat.mul_le_mul_left _ hleft)))
      (hq.trans (Nat.mul_le_mul_left _ hright))
  | all p hp =>
    let b := n + 1
    let e := quantifierDepth p
    have hh : 1 ≤ b ^ (e + 1) := Nat.one_le_pow (e + 1) b (by omega)
    change 1 + n * formulaVisits n p ≤ (1 + formulaNodes p) * b ^ (e + 1)
    rw [Nat.add_mul, Nat.one_mul]
    apply Nat.add_le_add hh
    calc
      n * formulaVisits n p ≤ b * (formulaNodes p * b ^ e) :=
        Nat.mul_le_mul (Nat.le_succ _) hp
      _ = formulaNodes p * b ^ (e + 1) := by rw [pow_succ]; ac_rfl

private theorem succ_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

theorem operationBudget_le_binary {σ : Signature} (φ : σ.language.Sentence)
    {x : List Bool} {n : Nat} (h : decodeSize x = some n) :
    operationBudget φ n x.length ≤
      (1 + (σ.symbols + 1) * (2 * formulaNodes φ + 1)) *
        2 ^ ((maxArity σ + quantifierDepth φ + 1) * x.length) := by
  let m := x.length
  let b := 2 ^ m
  let r := maxArity σ
  let q := quantifierDepth φ
  let s := σ.symbols
  let t := formulaNodes φ
  have hn : n + 1 ≤ b := (decodeSize_bounds h).2
  have hb : 1 ≤ b := Nat.one_le_pow m 2 (by decide)
  have hbr : 1 ≤ b ^ r := Nat.one_le_pow r b (by omega)
  have hbq : 1 ≤ b ^ q := Nat.one_le_pow q b (by omega)
  have hlen : positionCount σ n + 1 ≤ (s + 1) * b ^ r := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add ((positionCount_le σ n).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))) hbr
  have hv : 2 * formulaVisits n φ + 1 ≤ (2 * t + 1) * b ^ q := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    exact Nat.add_le_add
      (Nat.mul_le_mul_left _ ((formulaVisits_le φ n).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)))) hbq
  have he : b ≤ b ^ (r + q + 1) := by
    rw [pow_succ]
    simpa using Nat.mul_le_mul_right b (Nat.one_le_pow (r + q) b (by omega))
  have he' : b ^ (r + q) ≤ b ^ (r + q + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  change operationBudget φ n m ≤ (1 + (s + 1) * (2 * t + 1)) * 2 ^ ((r + q + 1) * m)
  rw [Nat.mul_comm (r + q + 1), pow_mul, Nat.add_mul, Nat.one_mul]
  calc
    operationBudget φ n m ≤ b + ((s + 1) * b ^ r) * ((2 * t + 1) * b ^ q) :=
      Nat.add_le_add (succ_le_two_pow m) (Nat.mul_le_mul hlen hv)
    _ = b + (s + 1) * (2 * t + 1) * b ^ (r + q) := by rw [pow_add]; ac_rfl
    _ ≤ _ := Nat.add_le_add he (Nat.mul_le_mul_left _ he')

end Silmaril.Computability.FiniteSpectrum.CertificateBounds.Proofs
