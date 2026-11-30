module

import Silmaril.Logic.Smt.NelsonOppen
import Silmaril.Logic.Smt.NelsonOppen.Arrangement.Examples
import Silmaril.Logic.Smt.NelsonOppen.Classic.Examples
import Silmaril.Logic.Smt.NelsonOppen.Properties.Examples
import Silmaril.Logic.Smt.NelsonOppen.Purification.Examples
import Silmaril.Logic.Smt.NelsonOppen.Search.Examples
import Silmaril.Logic.Smt.NelsonOppen.Search.Mixed.Examples
import Silmaril.Logic.Smt.NelsonOppen.UfliaBridge.Examples
import Silmaril.Proofs.Logic.Smt.NelsonOppen.UfliaBridge.Refutation.Example

/-! # Nelson–Oppen examples -/

namespace Silmaril.Logic.Smt.NelsonOppen.Examples

open Silmaril.Logic.Institution.Examples

private def lang : Language Bool where
  Op _ _ _ := Unit
  Rel _ _ := Unit

private def leftModel : FOL.Structure lang.toFOL where
  carrier _ := Bool
  op _ _ := false
  rel _ _ := False

private def rightModel : FOL.Structure lang.toFOL where
  carrier _ := ULift Bool
  op _ _ := ULift.up true
  rel _ args := ∀ i, args i = ULift.up true

private def lower (s : Bool) : rightModel.carrier s ≃ leftModel.carrier s :=
  Equiv.ulift

-- The two copies of a constant at the same profile can have different interpretations.
example :
    (glue leftModel rightModel lower).op ((lang.inl lang).ops (n := 0) (w := Fin.elim0)
      (s := false) ()) Fin.elim0 ≠
    (glue leftModel rightModel lower).op ((lang.inr lang).ops (n := 0) (w := Fin.elim0)
      (s := false) ()) Fin.elim0 := by
  change false ≠ true
  decide

private def leftSentence : FOL.Sentence lang.toFOL :=
  ⟨Fin.elim0, .not (.rel (n := 0) (w := Fin.elim0) () (fun i => i.elim0))⟩

-- Under a binder of the other sort, the unary predicate contains the value of the constant.
private def rightSentence : FOL.Sentence lang.toFOL :=
  ⟨Fin.elim0, .all (Δ := fun _ => false) (funext (fun i => i.elim0))
    (.all (Δ := Fin.cases true (fun _ => false)) (funext fun _ => rfl)
      (.not (.and (.eq (.var 0) (.app (n := 0) (w := Fin.elim0) () (fun i => i.elim0)))
        (.not (.rel (n := 1) (w := fun _ => true) () (fun _ => .var 0))))))⟩

example :
    glue leftModel rightModel lower ∈ (FOL.room (lang.sum lang).toFOL).modelsOf
      (FOL.Sentence.map (lang.inl lang) '' {leftSentence} ∪
        FOL.Sentence.map (lang.inr lang) '' {rightSentence}) := by
  apply (models_glue_iff leftModel rightModel lower _ _).2
  constructor
  · intro φ hφ
    obtain rfl := Set.mem_singleton_iff.mp hφ
    change ¬ False
    exact id
  · intro φ hφ
    obtain rfl := Set.mem_singleton_iff.mp hφ
    change rightSentence.Holds rightModel
    intro _ _ _ _ ⟨equal, notInPredicate⟩
    exact notInPredicate (fun _ => equal)

-- Alignment can change the given equivalence, including on a value used twice.
example : ∃ e : ∀ _ : Bool, Bool ≃ Bool, ∀ _ : Fin 2, e true false = true :=
  exists_equiv_align (A := fun _ => Bool) (B := fun _ => Bool) (fun _ => Equiv.refl Bool)
    (Γ := fun _ : Fin 2 => true) (fun _ => false) (fun _ => true)
    (fun _ _ _ => ⟨fun _ => HEq.rfl, fun _ => HEq.rfl⟩)

end Silmaril.Logic.Smt.NelsonOppen.Examples
