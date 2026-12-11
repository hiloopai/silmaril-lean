module

public import Silmaril.Logic.Lem.Recursion.Spine.BitReader.Defs
public import Silmaril.Logic.Lem.Library.Word.Bodies.Conversions
public import Silmaril.Logic.Lem.Recursion.Targets.Native.Defs
import Silmaril.Proofs.Logic.Lem.Recursion.Spine.BitReader

/-! # Agreement of the checked fold and the Word functional -/

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.BitReader
open Library Word.Bodies
variable {base} (s : Word.Representation.Shapes (Scalar.types base)) (t : Surface.Target)

theorem fixed : step s t (read s t) = read s t := Proofs.fixed s t

/-- The input can be any sequence of bits and the seed can be negative. -/
theorem read_eq : read s t = (fun i xs => xs.foldl (fun n b => n * 2 + b.toInt) i) :=
  (step_iff s t _).mp (fixed s t)

/-- A native candidate can be validated against one unfolding of the
original typed binding with the recursive function locally bound. -/
theorem determines : Native.Determines (stepTerm s t) (integerSite s t).runtime empty (read s t) := by
  rw [read_eq]
  exact fun f => Iff.trans eq_comm (step_iff s t f)

end Silmaril.Logic.Lem.Recursion.Spine.BitReader
