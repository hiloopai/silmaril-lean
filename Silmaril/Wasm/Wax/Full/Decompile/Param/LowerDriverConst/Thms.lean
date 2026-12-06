module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ParseString.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Literal.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamLowerDriverConst

/-! # The lowering driver on the constant template, at any locations

Every theorem here takes the elaboration witness as its only premise. The witness is
`Task.constElabWitnessAt` for the located template, or its `Loc.dummy` instance
`Task.constElabWitness` for `constAst b`. It is outstanding, as the elaboration lane's to prove.
Every lowering step is proved on the production definitions. Each theorem holds for every
`b : BitVec 32`; for the negative values, the minimum included, the `negFits 32` bound is
proved by signed arithmetic (#8813).

**The driver.**
* `lowerModule_constAstAt_of`: production `Lower.lowerModule (constAstAt b ls)` returns exactly
  `constLowered (intSpelling b)` at any locations `ls`. The stages never inspect a location.
  The field context agrees with `constFieldCtx b` on everything the lowering reads.
* `lowerModule_constAst_of`, `lowerModuleAll_constAst_of`: the `Loc.dummy` instance, on `constAst b`.

**Location transport.**
* `parseString_constText_constAstAt`: the module `parseString (constText b)` returns is
  `constAstAt b ls` for some locations `ls`, with every hint empty. This is premise-free. The
  proof inverts relocation on the parse result (`parseString_constText`). It concerns this
  template only and claims no location invariance of the lowering in general.
* `lowerModule_parse_of`: so that module lowers to `constLowered (intSpelling b)`. This
  discharges the `htrans` premise of `pipeline_constI32`.

**Compositions with the public resolve and parse theorems.** No other lowering lemma is used.
* `compileCore_constAst_of`: `RoundTrip.compileCore (constAst b) = .ok (constI32 b)`.
* `pipeline_constI32_of_witness`: the production source pipeline (decompile, render, parse,
  compile) returns `constI32 b`.

Byte encoding is not covered here.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

theorem constAstAt_dummy (b : BitVec 32) : constAstAt b .dummy = constAst b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constAstAt_dummy b

theorem constElabWitness_iff (b : BitVec 32) :
    Task.constElabWitnessAt b Loc.dummy Loc.dummy Loc.dummy Loc.dummy ↔ Task.constElabWitness b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.constElabWitness_iff b

theorem lowerModuleAll_constAstAt_of (b : BitVec 32) (ls : ConstLocs)
    (hW : Task.constElabWitnessAt b ls.fnField ls.lo ls.lop ls.li) :
    Lower.lowerModuleAll (constAstAt b ls) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAstAt_of b ls hW

theorem lowerModule_constAstAt_of (b : BitVec 32) (ls : ConstLocs)
    (hW : Task.constElabWitnessAt b ls.fnField ls.lo ls.lop ls.li) :
    Lower.lowerModule (constAstAt b ls) = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_constAstAt_of b ls hW

theorem lowerModuleAll_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Lower.lowerModuleAll (constAst b) {} =
      .ok (constLowered (Decompile.Literal.intSpelling b),
        [.leaf 0, .func 0 (Lower.stmtNodes (fun _ _ => none) [])], true, [], []) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModuleAll_constAst_of b hW

theorem lowerModule_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Lower.lowerModule (constAst b) = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_constAst_of b hW

theorem parseString_constText_constAstAt (b : BitVec 32) :
    ∃ ls, parseString (constText b) = .ok (constAstAt b ls) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.parseString_constText_constAstAt b

theorem lowerModule_parse_of (b : BitVec 32)
    (hW : ∀ lf lo lop li, Task.constElabWitnessAt b lf lo lop li) (p : Module Loc)
    (hp : parseString (constText b) = .ok p) :
    Lower.lowerModule p = .ok (constLowered (Decompile.Literal.intSpelling b)) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.lowerModule_parse_of b hW p hp

theorem compileCore_constAst_of (b : BitVec 32) (hW : Task.constElabWitness b) :
    Decompile.RoundTrip.compileCore (constAst b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.compileCore_constAst_of b hW

theorem pipeline_constI32_of_witness (b : BitVec 32)
    (hW : ∀ lf lo lop li, Task.constElabWitnessAt b lf lo lop li) :
    Decompile.RoundTrip.pipeline (constI32 b) = .ok (constI32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.pipeline_constI32_of_witness b hW

end Silmaril.Wasm.Wax.Full.Decompile.Param
