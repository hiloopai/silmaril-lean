module

public import Silmaril.Computability.FiniteSpectrum.Verifier.Defs
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Layout
import Silmaril.Proofs.Computability.FiniteSpectrum.Verifier.Scans

public section

namespace Silmaril.Computability.FiniteSpectrum.Verifier.Proofs

open CertificateBounds Logic.FirstOrder.FiniteModelCheck FirstOrder.Language

variable {σ : Signature} {n k : Nat}

private theorem allValues_true (visit : Fin n → Run Bool) (count : Nat) (h : count ≤ n)
    (acc : Bool) :
    (allValues visit count h acc).value = true ↔
      acc = true ∧ ∀ i : Fin n, i.val < count → (visit i).value = true := by
  induction count generalizing acc with
  | zero => simp [allValues]
  | succ count ih =>
    simp only [allValues, Run.bind, Run.charge, ih, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨ha, hlast⟩, hrest⟩
      refine ⟨ha, fun i hi => ?_⟩
      by_cases hlt : i.val < count
      · exact hrest i hlt
      · have he : i = ⟨count, h⟩ := Fin.ext (by dsimp; omega)
        exact he ▸ hlast
    · rintro ⟨ha, hx⟩
      exact ⟨⟨ha, hx ⟨count, h⟩ (by simp)⟩, fun i hi => hx i (by omega)⟩

private theorem allValues_steps (visit : Fin n → Run Bool) (count : Nat) (h : count ≤ n)
    (acc : Bool) (bound : Nat) (hv : ∀ i, (visit i).steps + 8 ≤ bound) :
    (allValues visit count h acc).steps ≤ 8 + count * bound := by
  induction count generalizing acc with
  | zero => simp [allValues]
  | succ count ih =>
    have hh := hv ⟨count, h⟩
    have ht := ih (Nat.le_of_succ_le h) (acc && (visit ⟨count, h⟩).value)
    simp only [allValues, Run.bind, Run.charge, Nat.add_mul, Nat.one_mul]
    omega

private theorem allValues_peak (visit : Fin n → Run Bool) (count : Nat) (h : count ≤ n)
    (acc : Bool) (bound : Nat) (hc : count ≤ bound) (hv : ∀ i, (visit i).peak ≤ bound) :
    (allValues visit count h acc).peak ≤ bound := by
  induction count generalizing acc with
  | zero => exact Nat.zero_le _
  | succ count ih =>
    exact max_le (hv ⟨count, h⟩) (max_le hc (ih (Nat.le_of_succ_le h) _ (by omega)))

private theorem evalTerm_slot (xs : Fin k → Fin n) (t : σ.language.Term (Empty ⊕ Fin k)) :
    evalTerm (Sum.elim default xs) t = xs (termSlot t) := by
  cases t with
  | var i => cases i with
    | inl e => exact Empty.elim e
    | inr => rfl
  | func e _ => exact Empty.elim e

theorem eval_value (bits : List Bool) (hlen : bits.length = positionCount σ n)
    (p : σ.language.BoundedFormula Empty k) (xs : Fin k → Fin n) :
    (Verifier.eval n bits p xs).value =
      Logic.FirstOrder.FiniteModelCheck.eval (tableOfBits σ n bits hlen) default p xs := by
  induction p with
  | falsum => rfl
  | equal s t =>
    simp only [Verifier.eval, Logic.FirstOrder.FiniteModelCheck.eval, evalTerm_slot]
    simp [Fin.ext_iff]
  | rel r ts =>
    simp only [Verifier.eval, Run.bind, Run.charge, index_value, Logic.FirstOrder.FiniteModelCheck.eval,
      Interpretation.rel, evalTerm_slot, tableOfBits]
    exact scanBit_value _ bits _
  | imp p q hp hq =>
    simp only [Verifier.eval, Logic.FirstOrder.FiniteModelCheck.eval, Run.bind, hp, hq]
  | all p ih =>
    simp only [Verifier.eval, Run.charge, Logic.FirstOrder.FiniteModelCheck.eval]
    have hall := allValues_true (fun i => Verifier.eval n bits p (Fin.snoc xs i)) n
      (Nat.le_refl n) true
    simp only [true_and, Fin.isLt, forall_const, ih] at hall
    apply Bool.eq_iff_iff.mpr
    simpa [List.all_eq_true] using hall

/-- Reserve eight instructions at each node for its enclosing quantifier iteration. -/
theorem eval_steps (bits : List Bool) (p : σ.language.BoundedFormula Empty k)
    (xs : Fin k → Fin n) :
    (Verifier.eval n bits p xs).steps + 8 ≤
      (layoutWork σ + 8 * (positionCount σ n + 1)) * formulaVisits n p := by
  let bound := layoutWork σ + 8 * (positionCount σ n + 1)
  have hb : 24 ≤ bound := by dsimp [bound, layoutWork]; omega
  change _ ≤ bound * formulaVisits n p
  induction p with
  | falsum | equal =>
    simp only [Verifier.eval, formulaVisits, Nat.mul_one]
    omega
  | rel r ts =>
    let block := blockSum n (precedingArities (σ := σ) r.1)
    let args := fun i => xs (termSlot (ts (Fin.cast r.2 i)))
    let offset := tupleOffset n args
    have hi : block.value + offset.value < positionCount σ n := by
      rw [show block.value + offset.value = _ from index_value r.1 args]
      exact (positionEquiv σ n ⟨r.1, args⟩).isLt
    have hr : σ.arity r.1 ≤ maxArity σ := Finset.le_sup (Finset.mem_univ _)
    have hs := blockSum_steps n (precedingArities (σ := σ) r.1) _ (precedingArities_bound r.1)
    have hlen : (precedingArities (σ := σ) r.1).length ≤ σ.symbols := by
      simp [precedingArities]
    have hs' : block.steps ≤ 8 + σ.symbols * (8 * (maxArity σ + 1) + 8) :=
      hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) 8)
    have ht : offset.steps = 8 * (σ.arity r.1 + 1) := tupleOffset_steps args
    have hbit := (scanBit_resource (block.value + offset.value) bits).1
    change block.steps + (offset.steps + (8 + (scanBit (block.value + offset.value) bits).steps))
      + 8 ≤ bound * 1
    dsimp only [bound, layoutWork]
    omega
  | imp p q hp hq =>
    have hp := hp xs
    have hq := hq xs
    simp only [Verifier.eval, Run.bind, formulaVisits, Nat.mul_add, Nat.mul_one]
    omega
  | all p ih =>
    have hs := allValues_steps (fun x => Verifier.eval n bits p (Fin.snoc xs x)) n
      (Nat.le_refl n) true (bound * formulaVisits n p) (fun x => ih (Fin.snoc xs x))
    simp only [Verifier.eval, Run.charge, formulaVisits, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_left_comm bound n]
    omega

theorem eval_peak (hn : 0 < n) (bits : List Bool) (p : σ.language.BoundedFormula Empty k)
    (xs : Fin k → Fin n) :
    (Verifier.eval n bits p xs).peak ≤ max n (positionCount σ n) := by
  let bound := max n (positionCount σ n)
  have hn' : n ≤ bound := (le_max_left _ _)
  change _ ≤ bound
  induction p with
  | falsum => exact Nat.zero_le _
  | equal s t =>
    exact max_le ((xs (termSlot s)).isLt.le.trans hn') ((xs (termSlot t)).isLt.le.trans hn')
  | rel r ts =>
    let block := blockSum n (precedingArities (σ := σ) r.1)
    let args := fun i => xs (termSlot (ts (Fin.cast r.2 i)))
    let offset := tupleOffset n args
    have hi : block.value + offset.value ≤ bound := by
      rw [show block.value + offset.value = _ from index_value r.1 args]
      exact (positionEquiv σ n ⟨r.1, args⟩).isLt.le.trans (le_max_right _ _)
    have hb : block.peak ≤ bound :=
      (blockSum_peak hn _).trans (max_le hn' ((Nat.le_add_right ..).trans hi))
    have ht : offset.peak ≤ bound :=
      (tupleOffset_peak hn _).trans (max_le hn' ((Nat.le_add_left ..).trans hi))
    exact max_le hb (max_le ht (max_le hi ((scanBit_resource _ bits).2.trans hi)))
  | imp p q hp hq => exact max_le (hp xs) (max_le (hq xs) (Nat.zero_le _))
  | all p ih =>
    exact max_le hn'
      (allValues_peak _ n (Nat.le_refl n) true bound hn' (fun x => ih (Fin.snoc xs x)))

end Silmaril.Computability.FiniteSpectrum.Verifier.Proofs
