module

public import Silmaril.X86.SqliteGetters.Guarded.Stock35401.Field.Defs
import Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.Field

@[expose] public section

namespace Silmaril.X86.SqliteGetters.Guarded.Stock35401

/-- The observed prefix and pinned snapshot have the same little-endian
field bytes. Interpret the normalized machine projection as the handwritten
C value query using the generated layout constants. -/
theorem FieldQuery.result_sound (field : FieldQuery) {cc : Compiler} {m : MState}
    {raw snapshot : BitVec 32} (readable : field.Readable cc m raw)
    (ready : field.query.Ready m snapshot) :
    field.result (field.observe (m.core.read .rdi) raw) = field.query.spec (m.core.read .rdi) snapshot :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.fieldResult field readable ready

/-- Compose a checked body execution with the common field proof on the
original pinned domain. -/
theorem FieldQuery.correct (field : FieldQuery) {cc : Compiler} {body : Body}
    (execution : field.Executes cc body) : field.query.Correct cc body :=
  Silmaril.Proofs.X86.SqliteGetters.Guarded.Stock35401.fieldCorrect field execution

end Silmaril.X86.SqliteGetters.Guarded.Stock35401
