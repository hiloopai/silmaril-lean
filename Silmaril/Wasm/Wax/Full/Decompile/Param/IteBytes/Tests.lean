module

import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytes.Thms

/-! # Executable regression tests: the shared `if` model's Wasm binary input

These `#guard`s run production `encodeModule?` and `Convert.decompileBytes` in the interpreter on
samples, including rotations. They are executable evidence, not proofs.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytesTests

meta section

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

def roundTrips (c a b : BTree) : Bool :=
  ((Silmaril.Wasm.Binaryen.Exe.encodeModule? (iMod c a b)).toOption.bind fun bs =>
    (Convert.decompileBytes ⟨bs.toArray⟩).toOption).map reprStr == some (reprStr (iAst c a b))

def cRot : BTree := .bin .rotl (.local 0) (.local 1)

#guard roundTrips (.local 0) (.blk (.local 1)) (.local 0)
#guard roundTrips cRot (.bin .rotr (.local 1) (.local 0)) (.blk (.blk (.local 0)))
#guard roundTrips (.bin .add (.blk (.local 0)) (.local 1)) (.local 1) (.local 0)

#guard iEncBound cRot (.local 1) (.local 0) < 2 ^ 32

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.IteBytesTests
