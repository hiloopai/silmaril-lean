module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefix.Thms

/-! # Executable regression tests: the shared `if` model's source prefix

These `#guard`s run production `RoundTrip.sourcePrefix` and `parseBytes` in the interpreter on
samples, including rotations and block-headed conditions. They are executable evidence, not proofs.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefixTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def ok (c a b : BTree) : Bool := (RoundTrip.sourcePrefix (iMod c a b)).toOption.isSome

#guard ok (.local 0) (.blk (.local 1)) (.local 0)
#guard ok (.bin .add (.blk (.local 0)) (.local 1)) (.bin .add (.blk (.local 0)) (.local 1))
  (.local 0)
#guard ok (.bin .rotl (.local 0) (.local 1)) (.local 1) (.bin .rotr (.local 1) (.local 0))

#guard (parseBytes (iModText (.local 0) (.blk (.local 1)) (.local 0)).toUTF8).toOption.isSome

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteSourcePrefixTests
