module

public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Builtin.Write.Concrete
public import Silmaril.Wasm.Execution.ForthEngine.Step.Effect

/-! # Returning from a builtin and advancing the resident interpreter -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit

/-- Replace the inputs by the provider's top-first results, then advance past
the builtin. The caller checks arities and space before entering this path. -/
def image (im : Image) (sig : Words.Signature) (ys : List Cell) : Image :=
  let base := im (.hdr .sp) - BitVec.ofNat 32 sig.inputs
  ((Write.apply base im ys).put (.hdr .sp) (base + BitVec.ofNat 32 sig.outputs)).put
    (.hdr .pc) (im (.hdr .pc) + 1)

/-- Exact byte stores in the private memory after a normal provider return.
The stack and program counters are computed from the pre-commit headers. -/
def mem? (im : Image) (sig : Words.Signature) (ys : List Cell)
    (mi : Core.MemInst) : Option Core.MemInst := do
  let m ← Write.applyMem? (im (.hdr .sp) - BitVec.ofNat 32 sig.inputs) mi ys
  Step.writeMem m (Step.snapshot im [] (headers sig))

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Commit
