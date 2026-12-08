module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.IteTopModel.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.BytesGrammar.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamIteBytes

/-! # The shared `if` model's Wasm binary input: decompile from bytes

This concerns **Wasm binary** bytes, decoded by production `Convert.decompileBytes`. It is
distinct from the Wax UTF-8 source parse (`IteSourcePrefix`). Everything below holds for every
tree triple of the shared all-`i32` `if` model, **rotations included**. Three things are stated
separately:

* **AST exactness, for any bytes in the grammar** (`decompileBytes_iMod_of_encodes`). Any bytes
  that `Encodes` the Core module `iMod c a b` (the binary grammar of `BytesGrammar`) decompile to
  exactly the AST `iAst c a b`. Two steps compose:
  * exact **Core** decoding, which is internal to the reused seam
    `BytesGrammar.decompileBytes_of_encodes_decompile` (with the locals limit
    `iMod_withinLocalsLimit`; the model declares no locals);
  * production `Convert.decompile` on that Core module (`decompile_i`).

  This file proves no new decoder equality. The Core model carries no source identifiers or
  name metadata; its export name `"run"` is part of the module and is encoded. `decompile_i`
  fixes the canonical identifiers `t_0`, `f_0`, `x_k` that the decompiler chooses from indices.
  The one type, one function and one export need no renumbering.
* **Encoder-produced bytes** (`decompileBytes_iMod_of_encoded`). When production
  `encodeModule? (iMod c a b) = .ok bs`, the bytes `bs` decompile to `iAst c a b`.
* **Encoder success under the byte bound** (`iMod_encodeModule_ok`,
  `iMod_encode_decompileBytes`). Production `encodeModule?` succeeds on `iMod c a b` when
  `iEncBound c a b < 2 ^ 32`. `iEncBound` is a sufficient upper bound on the code-section size,
  not necessarily the actual size, so this condition guarantees the u32 length fits. The type and
  export section bounds are constants. The proof embeds the model as the `XTrees` function
  `iFnX c a b` (`iMod_eq_xtreesModL`). The merged encoder lane (`XTreeModuleEncode`,
  `XTreeEncode`), with `BTreeEncode`'s embedding, is used read-only.

Not claimed: a bytes fixpoint (that re-encoding gives the original bytes), bytes outside the
grammar of `iMod c a b`, full binary coverage, lowering from source to binary, or semantics.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile

/-- The model declares no locals, so it is within the decoder's locals limit. -/
theorem iMod_withinLocalsLimit (c a b : BTree) :
    Silmaril.Wasm.Binary.Core.WithinLocalsLimit (iMod c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes.iMod_withinLocalsLimit c a b

/-- **AST exactness for any bytes in the grammar**: they decompile to `iAst c a b`. The Core
decoding is the reused `BytesGrammar` seam. -/
theorem decompileBytes_iMod_of_encodes {c a b : BTree} {bytes : ByteArray}
    (he : Silmaril.Wasm.Binary.Core.Encodes bytes.data.toList (iMod c a b)) :
    Convert.decompileBytes bytes = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes.decompileBytes_iMod_of_encodes he

/-- **Encoder-produced bytes** decompile to `iAst c a b`. -/
theorem decompileBytes_iMod_of_encoded {c a b : BTree} {bs : List UInt8}
    (henc : Silmaril.Wasm.Binaryen.Exe.encodeModule? (iMod c a b) = .ok bs) :
    Convert.decompileBytes ⟨bs.toArray⟩ = .ok (iAst c a b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes.decompileBytes_iMod_of_encoded henc

/-- The model is the one-function `XTrees` module of `iFnX c a b`. -/
theorem iMod_eq_xtreesModL (c a b : BTree) : iMod c a b = xtreesModL [("run", iFnX c a b)] :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes.iMod_eq_x c a b

/-- The encoder lane's code-section bound for the model is `iEncBound c a b`. -/
theorem codeBound_iFnX (c a b : BTree) :
    xModCodeBound [("run", iFnX c a b)] = iEncBound c a b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes.codeBound_i c a b

/-- **Encoder success**: production `encodeModule?` succeeds under the sufficient bound. -/
theorem iMod_encodeModule_ok (c a b : BTree) (hb : iEncBound c a b < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (iMod c a b) = .ok bs :=
  Proofs.Wasm.Wax.Full.Decompile.Param.IteBytes.encodeModule_i c a b hb

/-- **The encoder's bytes exist and decompile to exactly `iAst c a b`.** -/
theorem iMod_encode_decompileBytes (c a b : BTree) (hb : iEncBound c a b < 2 ^ 32) :
    ∃ bs, Silmaril.Wasm.Binaryen.Exe.encodeModule? (iMod c a b) = .ok bs ∧
      Convert.decompileBytes ⟨bs.toArray⟩ = .ok (iAst c a b) :=
  (iMod_encodeModule_ok c a b hb).imp fun _ h => ⟨h, decompileBytes_iMod_of_encoded h⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param
