module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerI64Out.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamResolveI64

/-! # Resolve and project the lowered `i64` constant template

`resolveToCore` is the stage of `RoundTrip.compileCore` after lowering (`Param/Compile/Defs.lean`):
`Resolve.module_` with default options, then the Core projection.

* `resolveToCore_constI64Lowered`: if the resolver's integer reader succeeds,
  `Resolve.intBits 64 s = .ok v`, then the lowered template `constI64Lowered s` resolves to the
  Core module `constI64` with those bits. This is the `i64` analogue of
  `resolveToCore_constLowered` (`i32`). The proof uses the same steps: a singleton lemma for the
  body's one `instrs` call, then kernel evaluation of the literal-free remainder.
* `resolveToCore_constI64Lowered_intSpelling`: for every `b : BitVec 64`, the template with the
  decompiler's spelling resolves to exactly `constI64 b`. It reuses the merged reader readback
  `Literal.intBits_intSpelling`, which holds at every width.

The equation is premise-free and covers only the resolve stage. Elaboration, render, parse and the
source pipeline are not claimed here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem resolveToCore_constI64Lowered (s : String) (v : Nat) (h : Resolve.intBits 64 s = .ok v) :
    resolveToCore (constI64Lowered s) = .ok (constI64 v.toUInt64.toBitVec) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ResolveI64.resolveToCore_constI64Lowered s v h

theorem toUInt64_toNat_toBitVec (b : BitVec 64) : b.toNat.toUInt64.toBitVec = b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ResolveI64.toUInt64_toNat_toBitVec b

theorem resolveToCore_constI64Lowered_intSpelling (b : BitVec 64) :
    resolveToCore (constI64Lowered (Decompile.Literal.intSpelling b)) = .ok (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.ResolveI64.resolveToCore_constI64Lowered_intSpelling b

end Silmaril.Wasm.Wax.Full.Decompile.Param
