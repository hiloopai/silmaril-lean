module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstExp.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstI64Exp.Defs

@[expose] public section

/-! # The exported constant-global modules with the function export first

`gConstI32Exp b (some n)` and `gConstI64Exp b (some n)` (`Param.GlobalConstExp`,
`Param.GlobalConstI64Exp`) export the global as `n` before `"run" ↦ func 0`: field order, the
only order production `Convert.decompile` reproduces. The modules here have the same fields
and the **other** order, `["run" ↦ func 0, n ↦ global 0]`, which production rejects. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

/-- The `i32` constant-global module with exports `["run" ↦ func 0, n ↦ global 0]`. -/
def gConstI32ExpRev (b : BitVec 32) (n : String) : Silmaril.Wasm.Module :=
  { gConstI32 b with
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩,
      ⟨n, .global ⟨⟨0, by decide⟩⟩⟩] }

/-- The `i64` constant-global module with exports `["run" ↦ func 0, n ↦ global 0]`. -/
def gConstI64ExpRev (b : BitVec 64) (n : String) : Silmaril.Wasm.Module :=
  { gConstI64 b with
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩,
      ⟨n, .global ⟨⟨0, by decide⟩⟩⟩] }

end Silmaril.Wasm.Wax.Full.Decompile.Param
