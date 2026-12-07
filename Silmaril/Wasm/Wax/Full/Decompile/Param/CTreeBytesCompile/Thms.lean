module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTree.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeLowerK.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeBytesCompile

@[expose] public section

/-! # Constant trees from bytes, through Wax source, compiled back to Core

This is the byte-level form of the production structural pipeline (`pipeline_ctreeMod`). From
bytes that encode `treeMod t c.code`, production `Convert.decompileBytes` (certified decode,
validation, decompile), `Render.render`, `parseString` and `RoundTrip.compileCore` (lower, resolve,
Core projection) return `treeMod t c.code`.

* `decompileBytes_compile_ctree`: any bytes in the Core binary grammar of the module.
* `decompileBytes_compile_ctree_of_encoded`: the production encoder's bytes, whenever
  `encodeModule?` succeeds.

The only premise on the tree is `c.toK.elabDepth ≤ 99998`. The parser premise is discharged by
`parseCTree_holds` and lowering by `lowerCTree_of`, through `pipeline_ctreeMod`.

**Not claimed:** encoder success, canonical re-encoding, or semantics. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **From bytes in the grammar**: decompile, render, parse and compile back to the module. -/
theorem decompileBytes_compile_ctree {t : Silmaril.Wasm.IntType} {c : CTree t}
    {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (treeMod t c.code))
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s p, Convert.decompileBytes bytes = .ok a ∧ Render.render a = .ok s ∧
      parseString s = .ok p ∧ RoundTrip.compileCore p = .ok (treeMod t c.code) :=
  have ⟨s, p, hr, hq, hc⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesCompileP.stages hd
  ⟨_, s, p, decompileBytes_ctreeMod_of_encodes he, hr, hq, hc⟩

/-- **From the encoder's bytes**: decompile, render, parse and compile back to the module. -/
theorem decompileBytes_compile_ctree_of_encoded {t : Silmaril.Wasm.IntType} {c : CTree t}
    {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t c.code) = .ok bs)
    (hd : c.toK.elabDepth ≤ 99998) :
    ∃ a s p, Convert.decompileBytes ⟨bs.toArray⟩ = .ok a ∧ Render.render a = .ok s ∧
      parseString s = .ok p ∧ RoundTrip.compileCore p = .ok (treeMod t c.code) :=
  have ⟨s, p, hr, hq, hc⟩ := Proofs.Wasm.Wax.Full.Decompile.Param.CTreeBytesCompileP.stages hd
  ⟨_, s, p, decompileBytes_ctreeMod_of_encoded henc, hr, hq, hc⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
