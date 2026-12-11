module

import Silmaril.Logic.Lem.Numeric.Shallow.Matrix
import Silmaril.Logic.Lem.Numeric.Shallow.Elimination
import Silmaril.Logic.Lem.Numeric.Vector.Church.Satisfaction

/-! # Closed compilation of the parsed matrix and a boundary on universal truth -/

namespace Silmaril.Logic.Lem.Numeric.Matrix

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) (U : Core.TypeModel)

-- Compile the whole body, including both operations, with the generic
-- substitution. Neither target interprets a nominal matrix or vector.
private theorem readCell : sc.Readable (linked ht).prepared.types U :=
  fun _ _ _ => ⟨trivial, trivial⟩

example (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    Scheme.hol4Code (readCell ht U) v stem (Scheme.eliminate (byRow _)) (@Core.Data.model U) =
      (cell ht).atModel (carriers ht) := by
  rw [Scheme.hol4Code_eq, Scheme.eliminate_eq, byRow_value, value ht]

example :
    Scheme.isabelleCode (readCell ht U) (Scheme.eliminate (byRow _)) (@Core.Data.model U) =
      (cell ht).atModel (carriers ht) := by
  rw [Scheme.isabelleCode_eq, Scheme.eliminate_eq, byRow_value, value ht]

end Silmaril.Logic.Lem.Numeric.Matrix

namespace Silmaril.Logic.Lem.Numeric.Vector.Church

open Core (Term Hom)
private abbrev B : Core.Ty 0 := vec .bool 0
private abbrev Γ := ((show Core.Ctx 0 0 from Fin.elim0).push (.arr B .bool)).push B
private abbrev U := Core.TypeModel.unit

-- For every predicate p on empty vectors, p xs implies p [].
private def sentence : Core.Sentence Scheme.initial := Id.run do
  let test : Term Scheme.initial Γ (.arr B .bool) := .var 1
  let cond := (Core.Data.cond (Γ := Γ) .bool).map (Hom.left (G := fragment))
  let nil := (Vector.empty (Γ := Γ) .bool).map (Hom.right (F := Core.Data.fragment))
  return ⟨0, 2, Γ, .app (.app (.app cond (.app test (.var 0))) (.app test nil)) (.bool true)⟩

example : sentence.holds ⟨types U, Scheme.initialModel U⟩ := by
  intro δ ρ
  let xs : Fin 0 → Bool := ρ (0 : Fin 2)
  let p : (Fin 0 → Bool) → Bool := ρ (1 : Fin 2)
  change (if p xs then p Fin.elim0 else true) = true
  have eq : xs = Fin.elim0 := funext fun i => i.elim0
  rw [eq]; cases p Fin.elim0 <;> rfl

-- At width zero [] encodes as identity. Constant true is a new
-- inhabitant that an unrestricted target predicate can distinguish.
private def lowered := Inline.sentence data.withVectors sentence

example : ¬lowered.holds ⟨U, @Core.Data.model U⟩ := by
  intro h
  let ρ : @Core.Env _ _ U Fin.elim0 lowered.ctx :=
    Fin.cases (fun _ => true) (Fin.cases (fun f => f false) (fun i => i.elim0))
  exact Bool.noConfusion (show false = true from h Fin.elim0 ρ)

end Silmaril.Logic.Lem.Numeric.Vector.Church
