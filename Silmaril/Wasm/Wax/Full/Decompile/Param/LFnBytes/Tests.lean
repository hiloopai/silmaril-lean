module

import Silmaril.Wasm.Wax.Full.Decompile.Param.LFnBytes.Thms

/-! # `LFn` bytes: the source lane's representative `lRep`, with every premise discharged -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.LFnBytesTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

example : ∃ bs str p, Silmaril.Wasm.Binaryen.Exe.encodeModule? (lMod lRep) = .ok bs ∧
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (xtreesAstL [("run", lRep.toX)]) ∧
    Render.render (xtreesAstL [("run", lRep.toX)]) = .ok str ∧
    parseString str = .ok p ∧
    RoundTrip.compileCore p = .ok (lMod lRep) ∧
    Silmaril.Wasm.Binaryen.Exe.encodeModule? (lMod lRep) = .ok bs :=
  lMod_bytes_fixpoint lRep
    (by intro w hw; cases hw with
        | head => simp [LTree.NoRot]
        | tail _ h => cases h)
    (by intro w hw; cases hw with
        | head => simp [LTree.depth]
        | tail _ h => cases h)
    (by simp [lRep, LTree.NoRot]) (by simp [lRep, LTree.depth]) (by decide) (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.LFnBytesTests
