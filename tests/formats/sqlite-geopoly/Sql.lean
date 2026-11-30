module

import Silmaril.Formats.Sqlite.Geopoly.Sql.Defs

namespace Silmaril.Formats.Sqlite.Geopoly.Sql

private def square : Ring := ⟨(0, 0), (4, 0), (4, 4), [(0, 4)]⟩
private def triangle : Ring := ⟨(0, 0), (3, 0), (0, 3), []⟩

example : pointBeneathLine (0, 2) (0, 0) (3, 3) = .clear := by decide +kernel
example : pointBeneathLine (3, 2) (0, 0) (3, 3) = .beneath := by decide +kernel
example : pointBeneathLine (0, 0) (0, 0) (3, 3) = .onSegment := by decide +kernel
example : containsPoint (.decoded square) (4, 2) = .integer 1 := by decide +kernel
example : containsPoint (.decoded triangle) (1, 2) = .integer 1 := by decide +kernel
example : containsPoint (.decoded triangle) (1, 1) = .integer 2 := by decide +kernel
example : containsPoint (.decoded triangle) (1, 3) = .integer 0 := by decide +kernel
example : containsPoint .missing (2, 2) = .null := by decide +kernel
example : containsPoint .noMemory (2, 2) = .noMemory := by decide +kernel

private def pair (f : Argument Unit → Argument Unit → (Unit → Unit → Sweep) → Result)
    (s : Sweep) : Result :=
  f (.decoded ()) (.decoded ()) (fun _ _ => s)

example : pair overlap (.masks true true false) = .integer 0 := by decide +kernel
example : pair overlap .crossing = .integer 1 := by decide +kernel
example : pair overlap (.masks true true true) = .integer 1 := by decide +kernel
example : pair overlap (.masks false true true) = .integer 2 := by decide +kernel
example : pair overlap (.masks true false true) = .integer 3 := by decide +kernel
example : pair overlap (.masks false false true) = .integer 4 := by decide +kernel
example : pair within (.masks false true true) = .integer 1 := by decide +kernel
example : pair within (.masks true false true) = .integer 0 := by decide +kernel
example : pair within (.masks false false true) = .integer 2 := by decide +kernel
example : pair overlap .noMemory = .noMemory := by decide +kernel
example : pair within .noMemory = .noMemory := by decide +kernel
example : overlap (.decoded ()) .missing (fun _ _ => .noMemory) = .null := by decide +kernel
example : within .missing (.decoded ()) (fun _ _ => .noMemory) = .null := by decide +kernel
example : overlap .missing (.noMemory : Argument Unit) (fun _ _ => .crossing) = .noMemory := by decide +kernel

end Silmaril.Formats.Sqlite.Geopoly.Sql
