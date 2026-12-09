module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeEncode.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.BTreeBytes.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamBTreeEncode

@[expose] public section

/-! # The production encoder succeeds on `BTree` modules, within the code-section size bound

**The module is an `XTrees` module.** `bMod_eq_xtreesModL` proves that `bMod t e` is
`xtreesModL [("run", btFn t e)]`: the same type, function (no locals, the tree's code) and export.
The embedding `BTree.toX` maps a block to `XTree.block`, which the merged encoder lane already
handles (`XTreeEncode`: `encBlockType_num`, `encInstrs_xtree_bound`). `xtypesOkL_btFn` proves the
module passes `xtypesOkL`, since every tree types to `int t`.

**Encoder success.** `bMod_encodeModule_ok` proves that production `encodeModule?` succeeds on
`bMod t e` whenever `e.encBound + 16 < 2 ^ 32`. This is the **real code-section bound**:
`codeBound_btFn` shows it is exactly `xModCodeBound` of the module, and `xBound_toX` shows
`e.encBound` is the encoder lane's `xBound` of the embedded tree. The type and export section bounds
are evaluated, and the locals premise follows from the code bound (`XTreeModuleLocals`).

`bMod_encode_decompileBytes`: under the same bound, the encoder's bytes exist, and production
`decompileBytes` reads them as `bAst t e` (#9480).

**Scope.** This is encoder success only, and it holds for every `BTree` (rotations included) within
the size bound. The exact-bytes fixpoint (re-encoding the recovered module gives the same bytes)
is a separate slice. There is no claim about arbitrary input bytes, and no semantic claim. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- `bMod t e` is the one-function `XTrees` module of `btFn t e`. -/
theorem bMod_eq_xtreesModL (t : Silmaril.Wasm.IntType) (e : BTree) :
    bMod t e = xtreesModL [("run", btFn t e)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP.bMod_eq_x t e

/-- The module passes the `XTrees` typing check. -/
theorem xtypesOkL_btFn (t : Silmaril.Wasm.IntType) (e : BTree) :
    xtypesOkL [("run", btFn t e)] = true :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP.xtypesOk_b t e

/-- `e.encBound` is the encoder lane's byte bound `xBound` of the embedded tree. -/
theorem xBound_toX (t : Silmaril.Wasm.IntType) (e : BTree) : xBound (e.toX t) = e.encBound :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP.xBound_toX t e

/-- The code-section bound of the module is `e.encBound + 16`. -/
theorem codeBound_btFn (t : Silmaril.Wasm.IntType) (e : BTree) :
    xModCodeBound [("run", btFn t e)] = e.encBound + 16 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP.codeBound_b t e

/-- **The production encoder succeeds on `bMod t e`**, within the code-section bound. -/
theorem bMod_encodeModule_ok (t : Silmaril.Wasm.IntType) (e : BTree)
    (hb : e.encBound + 16 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.BTreeEncodeP.encodeModule_b t e hb

/-- **The encoder's bytes exist and decompile to `bAst t e`.** -/
theorem bMod_encode_decompileBytes (t : Silmaril.Wasm.IntType) (e : BTree)
    (hb : e.encBound + 16 < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod t e) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (bAst t e) :=
  (bMod_encodeModule_ok t e hb).imp fun _ h => ⟨h, decompileBytes_bMod_of_encoded h⟩

/-- **Kernel-checked instance**: the encoder succeeds on `bRight`, `bBody` and `bRep`. -/
theorem bMod_encodeModule_ok_representatives :
    (∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i64 bRight) = .ok bs) ∧
    (∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i32 bBody) = .ok bs) ∧
    (∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (bMod .i32 bRep) = .ok bs) :=
  ⟨bMod_encodeModule_ok _ _ (by decide), bMod_encodeModule_ok _ _ (by decide),
    bMod_encodeModule_ok _ _ (by decide)⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
