module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamGlobalConstResolve

/-! # Production `resolveToCore` of the lowered constant-global template

* **The resolve-and-project stage** (`resolveToCore_gConstLowered`): production `resolveToCore`
  (`Resolve.module_ {}`, then `Bridge.toCoreModule`) of the explicit target `gConstLowered s`
  is `gConstI32` of the value the production literal reader gives,
  `Resolve.intBits 32 s = .ok v`.
* **For every bit pattern** (`resolveToCore_gConstLowered_intSpelling`): with the canonical
  spelling `Literal.intSpelling b`, read back by the existing `Literal.intBits_intSpelling`, the
  result is exactly `gConstI32 b`, for all `2^32` values of `b`.

The target is the explicit model `gConstLowered`. Nothing here states that production lowering
produces it: `GlobalConstResolve.Tests` checks that executably on samples only. No lowering,
elaboration, source-prefix, WAT read-back or byte statement is made.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- **The resolve-and-project stage on the lowered constant-global template**, on success of the
literal reader. -/
theorem resolveToCore_gConstLowered (s : String) (v : Nat) (h : Resolve.intBits 32 s = .ok v) :
    resolveToCore (gConstLowered s) = .ok (gConstI32 v.toUInt32.toBitVec) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.resolveToCore_gConstLowered s v h

/-- **For every `i32` bit pattern**: the target with the canonical spelling resolves to
`gConstI32 b`. -/
theorem resolveToCore_gConstLowered_intSpelling (b : BitVec 32) :
    resolveToCore (gConstLowered (Literal.intSpelling b)) = .ok (gConstI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstResolve.resolveToCore_gConstLowered_intSpelling b

end Silmaril.Wasm.Wax.Full.Decompile.Param
