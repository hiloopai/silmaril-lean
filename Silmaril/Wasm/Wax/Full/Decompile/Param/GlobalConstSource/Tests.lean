module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSource.Thms

/-! # Executable checks of the two interfaces (run checks, not proofs)

For several literals, including `0`, a negative value and both `i32` extremes:
* `lex (gConstText b)` is exactly `gConstToks …` (`Task.lexGConst`);
* `parseTokens (gConstToks …)` succeeds, and its result, relocated to `Loc.dummy`, equals
  `gConstAst b` relocated to `Loc.dummy`. That is the decidable content of `Task.parseGConst`'s
  `SameUpToLoc`. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSourceTests

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param

meta def samples : List (BitVec 32) := [42, 0, -7, 0x7FFFFFFF, 0x80000000, 123456]

meta def lexOk (b : BitVec 32) : Bool :=
  match lex (gConstText b).toUTF8 with
  | .ok ts => ts.toList == (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)).toList
  | .error _ => false

meta def parseOk (b : BitVec 32) : Bool :=
  match parseTokens (gConstToks (decide (b.toInt < 0)) (toString b.toInt.natAbs)) with
  | .ok p => relocModule Loc.dummy p == relocModule Loc.dummy (gConstAst b)
  | .error _ => false

#guard samples.all lexOk
#guard samples.all parseOk

end Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConstSourceTests
