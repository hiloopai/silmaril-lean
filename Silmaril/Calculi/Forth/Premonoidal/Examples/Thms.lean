module

public import Silmaril.Calculi.Forth.Premonoidal.Examples.Defs
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Examples.Agreement

/-! # Machine agreement, a preserved frame, and failure of interchange -/

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Examples
open Typed Concrete CategoryTheory
open scoped PremonoidalCategory

theorem duplicate_models : Models Typed.Examples.machine (handler duplicate) :=
  Proofs.duplicate_models

section Choice
open Typed.Examples

theorem choose_result (b : Bool) :
    (((model machine.test duplicate).denote choose).of (argument b) : Stack spec _).val =
      if b then [.inr 7, .inr 7] else [.inr 9, .inr 9] := by
  rw [agreement]
  cases b <;> rfl

/-- Both named arms work above any stack of untouched, possibly heterogeneous, cells. -/
theorem choose_frame (b : Bool) {s : Shape Kind} (xs : Stack spec s) :
    Eval machine ⟨choose.erase, .inl b :: xs.val, []⟩
      (.ok ((if b then [.inr 7, .inr 7] else [.inr 9, .inr 9]) ++ xs.val)) := by
  refine (eval_iff (choose.frame s) duplicate_models (Data.append (argument b) xs) _).mpr ?_
  rw [frame_agreement, frame_append, agreement]
  cases b <;> rfl

end Choice

namespace EffectOrder

theorem different : tick true ⋉ tick false ≠ tick true ⋊ tick false := Proofs.different

theorem not_central : ¬ PremonoidalCategory.IsCentral (tick true) :=
  fun h => different (h.1 (tick false))

example (b : Bool) :
    ((model id counter).denote ((word true).seq (word false))).of (Data.empty.push b) 0 =
      (Data.empty.push b, 2) := by
  rw [agreement]
  rfl

example (b : Bool) :
    ((model id counter).denote ((word false).seq (word true))).of (Data.empty.push b) 0 =
      (Data.empty.push b, 1) := by
  rw [agreement]
  rfl

example (b : Bool) :
    ((model id fails).denote (word true)).of (Data.empty.push b) = Except.error .invalidOperand := by
  rw [agreement]
  rfl

/-- The same well-typed word can violate locality under a whole-stack handler. -/
theorem clobber_changes_frame :
    ((word true).denote id clobber (Data.empty.push true)).val ≠ [true] := by decide

end EffectOrder
end Silmaril.Calculi.Forth.Premonoidal.Examples
