module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamMemGlobalSource

public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

variable (rs : List Row) (b : BitVec 32) (n : String)

/-- The only validation condition in this family concerns the memory limits. -/
theorem validates_iff : (Validation.validate? (core rs b n)).isSome ↔ ∀ r ∈ rs, r.2.Valid :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.validates_iff rs b n

theorem validate (hv : ∀ r ∈ rs, r.2.Valid) :
    Validation.validate? (core rs b n) = some ⟨[], [.global ⟨.const, .num (.int .i32)⟩]⟩ :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.validate rs b n hv

/-- No memory target can capture the export of global zero, even without a count bound. -/
theorem loweredExports : Convert.loweredExports (core rs b n) 0 0 = (core rs b n).exports :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.loweredExports rs b n

/-- Exact canonical fields, before rendering or parsing. -/
theorem decompile (hv : ∀ r ∈ rs, r.2.Valid) : Convert.decompile (core rs b n) = .ok (ast rs b n) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.MemGlobalSource.decompile rs b n hv

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
