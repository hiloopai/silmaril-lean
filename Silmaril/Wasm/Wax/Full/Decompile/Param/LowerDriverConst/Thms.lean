module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Relocate.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerDriverConst

/-! # The lowering driver on the constant template, at any locations

Every theorem here is unconditional and holds for every `b : BitVec 32`, the minimum included.
The elaboration step is `constElabWitnessAt_holds`, the elaboration lane's public theorem
(`ConstWitness/Thms.lean`). Every lowering step is proved on the production definitions.

**The driver.**
* `lowerModule_constAstAt`: production `Lower.lowerModule (constAstAt b ls)` returns exactly
  `constLowered (intSpelling b)` at any locations `ls`. The stages never inspect a location.
  The field context agrees with `constFieldCtx b` on everything the lowering reads.
* `lowerModule_constAst`, `lowerModuleAll_constAst`: the `Loc.dummy` instance, on `constAst b`.

**Location transport.**
* `parseString_constText_constAstAt`: the module `parseString (constText b)` returns is
  `constAstAt b ls` for some locations `ls`, with every hint empty. The proof inverts
  relocation on the parse result (`parseString_constText`). It concerns this template only and
  claims no location invariance of the lowering in general.
* `lowerModule_parse`: so that module lowers to `constLowered (intSpelling b)`.
* `lowerModule_of_sameUpToLoc`: more generally, every module equal to `constAst b` up to
  locations (`SameUpToLoc`) lowers to `constLowered (intSpelling b)`: relocation inverts it to
  `constAstAt b ls` for some `ls`.

**Compositions with the public resolve and parse theorems.**
* `compileCore_constAst`: `RoundTrip.compileCore (constAst b) = .ok (constI32 b)`.
* `pipeline_constI32_self`: the production source pipeline (decompile, render, parse, compile)
  returns `constI32 b`.

Byte encoding is not covered here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem constAstAt_dummy (b : BitVec 32) : constAstAt b .dummy = constAst b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constAstAt_dummy b

theorem lowerModuleAll_constAstAt (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerModuleAll (constAstAt b ls) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAstAt b ls

theorem lowerModuleAll_constAst (b : BitVec 32) :
    Lower.lowerModuleAll (constAst b) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst b

theorem lowerModule_constAstAt (b : BitVec 32) (ls : ConstLocs) :
    Lower.lowerModule (constAstAt b ls) = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_constAstAt b ls

theorem lowerModule_constAst (b : BitVec 32) :
    Lower.lowerModule (constAst b) = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_constAst b

theorem parseString_constText_constAstAt (b : BitVec 32) :
    ∃ ls, parseString (constText b) = .ok (constAstAt b ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.parseString_constText_constAstAt b

theorem lowerModule_parse (b : BitVec 32) (p : Module Loc)
    (hp : parseString (constText b) = .ok p) :
    Lower.lowerModule p = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_parse b p hp

theorem lowerModule_of_sameUpToLoc (b : BitVec 32) (p : Module Loc)
    (h : SameUpToLoc p (constAst b)) :
    Lower.lowerModule p = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_of_sameUpToLoc b p h

theorem compileCore_constAst (b : BitVec 32) :
    Decompile.RoundTrip.compileCore (constAst b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.compileCore_constAst b

theorem pipeline_constI32_self (b : BitVec 32) :
    Decompile.RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.pipeline_constI32_self b

end Silmaril.Wasm.Wax.Full.Decompile.Param
