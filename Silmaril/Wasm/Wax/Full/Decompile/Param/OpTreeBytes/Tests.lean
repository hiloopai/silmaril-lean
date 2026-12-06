module

import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
import Silmaril.Wasm.Binaryen.Exe.Encode
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.OpTree.Defs
meta import Silmaril.Wasm.Binaryen.Exe.Encode

/-! # Executable regression tests: byte entry for operator-tree modules

These `#guard`s run in the interpreter. They are not proofs. For each sample they run the
production encoder `encodeModule?` on `treeMod t (e.code t)`, require it to succeed, then run
production `Convert.decompileBytes` on the bytes and require exactly `treeAst t e`. That bounds,
on samples, the encoder-success premise of `decompileBytes_treeMod_of_encoded`. The samples are
all 62 trees of depth at most 1 over all fifteen operators, at `i32` and `i64`, and all 590 trees
of depth at most 2 over `-`, `*` and `.rotl`, at `i32`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeBytesTests

meta section

open Silmaril.Wasm.Wax.Full

def ops : List Silmaril.Wasm.IntBinOp :=
  [.add, .sub, .mul, .div .signed, .div .unsigned, .rem .signed, .rem .unsigned, .and, .or, .xor,
   .shl, .shr .signed, .shr .unsigned, .rotl, .rotr]

/-- Every tree of depth at most `d` over the operators `os`. -/
def allTrees (os : List Silmaril.Wasm.IntBinOp) : Nat → List OpTree
  | 0 => [.param 0, .param 1]
  | d + 1 => [.param 0, .param 1] ++ (os.flatMap fun o => (allTrees os d).flatMap fun a =>
      (allTrees os d).map fun b => OpTree.bin o a b)

def depth1 : List OpTree := allTrees ops 1
def depth2 : List OpTree := allTrees [.sub, .mul, .rotl] 2

def bytesOk (t : Silmaril.Wasm.IntType) (e : OpTree) : Bool :=
  match Silmaril.Wasm.Binaryen.Exe.encodeModule? (treeMod t (e.code t)) with
  | .ok bs => match Convert.decompileBytes ⟨bs.toArray⟩ with
    | .ok a => a == treeAst t e
    | .error _ => false
  | .error _ => false

#guard depth1.length == 62
#guard depth2.length == 590
#guard depth1.all (bytesOk .i32)
#guard depth1.all (bytesOk .i64)
#guard depth2.all (bytesOk .i32)

end

end Silmaril.Wasm.Wax.Full.Decompile.Param.OpTreeBytesTests
