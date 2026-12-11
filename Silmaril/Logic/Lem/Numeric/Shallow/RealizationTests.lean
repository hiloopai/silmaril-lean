module

import Silmaril.Logic.Lem.Numeric.Shallow.Diagonal
import Silmaril.Logic.Lem.Numeric.Shallow.MatrixCode
import Silmaril.Logic.Lem.Numeric.Shallow.Realization

/-! # Canonical vector inputs and two stages of specialization -/

namespace Silmaril.Logic.Lem.Numeric.Vector.Church

private abbrev flag : Core.Ty 0 := .bool
private abbrev U := Core.TypeModel.unit

-- At width zero a constant Boolean function is outside the image.
example : encode (T := U) flag 0 Fin.elim0 (decode (T := U) flag 0 Fin.elim0 (fun _ => false)) true = true :=
  rfl

-- Endpoints 1 and 3 select the last two entries. Index 0 selects the middle one.
private def test : Core.Term pure Fin.elim0 flag :=
  .app (getGather flag 3 (Pattern.sliceIndex 1 2 (by decide)) 0)
    (literal flag 3 fun i => .bool (i.val != 1))

private theorem middle : letI := U; test.value (noGlobals U) Fin.elim0 = false := rfl

example : readIsabelle U test Fin.elim0 = false := by
  rw [readIsabelle_eq]; exact middle

example (v : HOL4.FromLem.Family.Vocabulary 0) :
    letI := U
    HOL4.FromLem.Family.read v test "middle" (noGlobals U) Fin.elim0 = false := by
  let _ := U
  rw [HOL4.FromLem.Family.read_eq]; exact middle

end Silmaril.Logic.Lem.Numeric.Vector.Church

namespace Silmaril.Logic.Lem.Numeric.Matrix.Diagonal
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle) (U : Core.TypeModel)
  (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String)

-- Specializing the translated pure implementation twice agrees with
-- compiling a call to the actual export at the composed substitution.
example :
    Scheme.Values.pull (Scheme.Values.pull (hol4Code U ht v stem) element sizes diagonal) Ty.param last finalIndex =
      composed.hol4Values v stem (batch ht) ((linked ht).development.world.runtimeAt (carriers ht)) := by
  rw [hol4Code_eq, native, hol4]

example :
    Scheme.Values.pull (Scheme.Values.pull (isabelleCode U ht) element sizes diagonal) Ty.param last finalIndex =
      composed.isabelleValues (batch ht) ((linked ht).development.world.runtimeAt (carriers ht)) := by
  rw [isabelleCode_eq, native, isabelle]

end Silmaril.Logic.Lem.Numeric.Matrix.Diagonal
