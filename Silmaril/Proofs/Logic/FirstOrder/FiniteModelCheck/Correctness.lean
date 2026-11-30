module

public import Silmaril.Logic.FirstOrder.FiniteModelCheck.Defs

public section

namespace Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck

open FirstOrder.Language Silmaril.Logic.FirstOrder.FiniteModelCheck

variable {σ : Signature} {n : Nat}

theorem mem_interpretations (table : Interpretation σ n) : table ∈ interpretations σ n := by
  let bits : Fin (positionCount σ n) → Fin 2 :=
    fun i => finTwoEquiv.symm (table ((positionEquiv σ n).symm i))
  let code := finFunctionFinEquiv bits
  refine List.mem_map.mpr ⟨code.val, List.mem_range.mpr code.isLt, ?_⟩
  funext pos
  change code.val.testBit (positionEquiv σ n pos).val = table pos
  calc
    _ = finTwoEquiv (finFunctionFinEquiv.symm code (positionEquiv σ n pos)) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      rw [Bool.eq_iff_iff]
      simp [finTwoEquiv, finFunctionFinEquiv, Equiv.ofRightInverseOfCardLE, beq_iff_eq, Fin.ext_iff]
    _ = table pos := by simp [code, bits]

theorem evalTerm_eq_realize {α : Type*} (table : Interpretation σ n)
    (v : α → Fin n) (t : σ.language.Term α) :
    evalTerm v t = @Term.realize _ _ table.toStructure _ v t := by
  cases t with
  | var => rfl
  | func f _ => exact Empty.elim f

theorem eval_eq_true_iff {α : Type*} (table : Interpretation σ n) (v : α → Fin n)
    {k : Nat} (φ : σ.language.BoundedFormula α k) (xs : Fin k → Fin n) :
    eval table v φ xs = true ↔ @BoundedFormula.Realize _ _ table.toStructure _ _ φ v xs := by
  induction φ with
  | falsum => simp [eval, BoundedFormula.Realize]
  | equal s t => simp [eval, BoundedFormula.Realize, evalTerm_eq_realize table]
  | rel r ts =>
    simp only [eval, BoundedFormula.Realize, ← evalTerm_eq_realize table]
    rfl
  | imp p q ihp ihq =>
    simp only [eval, BoundedFormula.Realize, ← ihp, ← ihq]
    cases eval table v p xs <;> simp
  | all p ih =>
    simp only [eval, BoundedFormula.Realize, List.all_eq_true, List.mem_finRange, true_implies]
    exact forall_congr' fun x => ih (Fin.snoc xs x)

theorem evalSentence_eq_true_iff (table : Interpretation σ n) (φ : σ.language.Sentence) :
    evalSentence table φ = true ↔ @Sentence.Realize _ _ table.toStructure φ := by
  exact eval_eq_true_iff table default φ default

theorem spectrumDecide_eq_true_iff_fin (φ : σ.language.Sentence) (n : Nat) :
    spectrumDecide φ n = true ↔
      0 < n ∧ ∃ S : σ.language.Structure (Fin n), @Sentence.Realize _ _ S φ := by
  simp only [spectrumDecide, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    mem_interpretations, true_and]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨table, h⟩
    exact ⟨table.toStructure, (evalSentence_eq_true_iff table φ).mp h⟩
  · rintro ⟨S, h⟩
    classical
    let table : Interpretation σ n := fun ⟨r, args⟩ => decide (S.RelMap ⟨r, rfl⟩ args)
    have hS : table.toStructure = S := by
      apply Structure.ext
      · funext k f _
        exact Empty.elim f
      · funext k r args
        obtain ⟨r, rfl⟩ := r
        apply propext
        change decide (S.RelMap ⟨r, rfl⟩ args) = true ↔ S.RelMap ⟨r, rfl⟩ args
        simp only [decide_eq_true_eq]
    exact ⟨table, (evalSentence_eq_true_iff table φ).mpr (hS.symm ▸ h)⟩

end Silmaril.Proofs.Logic.FirstOrder.FiniteModelCheck
