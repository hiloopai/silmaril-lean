module

public import Silmaril.Wasm.Wax.Full.Compile.Binary.Leb.Defs
public import Silmaril.Wasm.Binary.Basic
import Silmaril.Wasm.Binary.Core.Readback.IndexThms
import Silmaril.Wasm.Binaryen.Exe.GcEncodeSound
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar

public section

namespace Silmaril.Wasm.Wax.Full.Binary

/-- The signed section-index writer produces legal u32 bytes. This includes
the termination and unused-bit checks even when the encoding is non-minimal. -/
theorem sleb_U32 {n : Nat} (h : n < 2 ^ 32) : Wasm.Binary.U32 (sleb (n : Int)) n := by
  rw [Proofs.Wasm.Wax.Full.Compile.Binary.CoreGrammar.sleb_eq_encS]
  exact Wasm.Binary.S33.u32 (Binaryen.Exe.encS_typeIdx_sound ⟨⟨n, h⟩⟩)

end Silmaril.Wasm.Wax.Full.Binary
