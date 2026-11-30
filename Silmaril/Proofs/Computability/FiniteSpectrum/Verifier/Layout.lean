module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier.Proofs

open CertificateBounds Logic.FirstOrder.FiniteModelCheck

@[simp] theorem blockSize_value (n a : Nat) : (blockSize n a).value = n ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => simp [blockSize, Run.bind, ih, pow_succ]

@[simp] theorem blockSize_steps (n a : Nat) : (blockSize n a).steps = 8 * (a + 1) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [blockSize, Run.bind, ih]; omega

theorem blockSize_peak {n : Nat} (hn : 0 < n) (a : Nat) :
    (blockSize n a).peak ≤ max n (blockSize n a).value := by
  induction a with
  | zero => exact (le_max_right _ _)
  | succ a ih =>
    have hp : (blockSize n a).value ≤ (blockSize n a).value * n := by
      simpa using Nat.mul_le_mul_left (blockSize n a).value hn
    simp only [blockSize, Run.bind]
    exact max_le (ih.trans (max_le_max_left _ hp)) (Nat.le_refl _)

@[simp] theorem blockSum_value (n : Nat) (as : List Nat) :
    (blockSum n as).value = (as.map (fun a => n ^ a)).sum := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [blockSum, Run.bind, ih]

theorem blockSum_steps (n : Nat) (as : List Nat) (a : Nat) (ha : ∀ b ∈ as, b ≤ a) :
    (blockSum n as).steps ≤ 8 + as.length * (8 * (a + 1) + 8) := by
  induction as with
  | nil => simp [blockSum]
  | cons b as ih =>
    have hb := ha b (by simp)
    have hs := ih (fun c hc => ha c (by simp [hc]))
    simp only [blockSum, Run.bind, blockSize_steps, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem blockSum_peak {n : Nat} (hn : 0 < n) (as : List Nat) :
    (blockSum n as).peak ≤ max n (blockSum n as).value := by
  induction as with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    simp only [blockSum, Run.bind]
    exact max_le ((blockSize_peak hn a).trans (max_le_max_left _ (Nat.le_add_right ..)))
      (max_le (ih.trans (max_le_max_left _ (Nat.le_add_left ..))) (le_max_right _ _))

theorem arities_bound (σ : Signature) : ∀ a ∈ arities σ, a ≤ maxArity σ := by
  intro a ha
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp ha
  exact Finset.le_sup (Finset.mem_univ r)

theorem precedingArities_bound {σ : Signature} (r : Fin σ.symbols) :
    ∀ a ∈ precedingArities (σ := σ) r, a ≤ maxArity σ := by
  intro a ha
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
  exact Finset.le_sup (Finset.mem_univ (Fin.castLE r.isLt.le i))

theorem tableSize_value (σ : Signature) (n : Nat) :
    (blockSum n (arities σ)).value = positionCount σ n := by
  simp [positionCount, arities, List.map_ofFn, List.sum_ofFn]

theorem precedingSize_value {σ : Signature} (n : Nat) (r : Fin σ.symbols) :
    (blockSum n (precedingArities (σ := σ) r)).value =
      ∑ i : Fin r.val, n ^ σ.arity (Fin.castLE r.isLt.le i) := by
  simp [precedingArities, List.map_ofFn, List.sum_ofFn]

theorem tupleOffset_value {n a : Nat} (args : Fin a → Fin n) :
    (tupleOffset n args).value = (finFunctionFinEquiv args).val := by
  rw [finFunctionFinEquiv_apply]
  induction a with
  | zero => simp [tupleOffset]
  | succ a ih =>
    simp only [tupleOffset, Run.bind, ih, Fin.sum_univ_succ, Fin.val_zero, pow_zero,
      Nat.mul_one, Function.comp_apply, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ac_rfl

theorem tupleOffset_steps {n a : Nat} (args : Fin a → Fin n) :
    (tupleOffset n args).steps = 8 * (a + 1) := by
  induction a with
  | zero => rfl
  | succ a ih => simp only [tupleOffset, Run.bind, ih]; omega

theorem tupleOffset_peak {n a : Nat} (hn : 0 < n) (args : Fin a → Fin n) :
    (tupleOffset n args).peak ≤ max n (tupleOffset n args).value := by
  induction a with
  | zero => exact Nat.zero_le _
  | succ a ih =>
    let tail := tupleOffset n (args ∘ Fin.succ)
    have h : tail.value ≤ (args 0).val + n * tail.value := by
      have h := Nat.mul_le_mul_right tail.value hn
      simp only [Nat.one_mul] at h
      omega
    simp only [tupleOffset, Run.bind]
    exact max_le ((ih _).trans (max_le_max_left _ h)) (Nat.le_refl _)

theorem index_value {σ : Signature} {n : Nat} (r : Fin σ.symbols)
    (args : Fin (σ.arity r) → Fin n) :
    (blockSum n (precedingArities (σ := σ) r)).value + (tupleOffset n args).value =
      (positionEquiv σ n ⟨r, args⟩).val := by
  rw [precedingSize_value, tupleOffset_value]
  exact (finSigmaFinEquiv_apply (n := fun i => n ^ σ.arity i)
    ⟨r, finFunctionFinEquiv args⟩).symm

end Silmaril.Computability.FiniteSpectrum.Verifier.Proofs
