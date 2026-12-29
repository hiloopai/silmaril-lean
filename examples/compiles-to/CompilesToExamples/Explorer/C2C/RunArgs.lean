module

public import CompilesToExamples.Explorer.C2C.Defs
public import CompilesToExamples.Straight.Defs
public import Silmaril.Project.Shapes.CompilesTo.Translate.Thms

namespace CompilesToExamples.Explorer.C2C

/-- The arguments `1, 2, 3`. -/
@[expose] public def args123 : Silmaril.X86.SystemV.CApi.Arguments [.int32, .int32, .int32] :=
  .cons (kind := .int32) (1 : BitVec 32) (.cons (kind := .int32) (2 : BitVec 32)
    (.cons (kind := .int32) (3 : BitVec 32) .nil))

end CompilesToExamples.Explorer.C2C
