module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.I64BodyElab.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PipelineI64.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamI64BodyElab

/-! # Production elaboration of the `() → i64` literal body, and the closed `i64` round trip

**Elaboration** (`elabFuncWith_constI64`). Take every `b : BitVec 64`, both signs and the signed
minimum included; every location; every module environment; and every function-reference list
`refs`. Production `Elab.run env (elabFuncWith (configWith refs false) [] [.i64]
[i64LitAt b lo lop li lc] lf none)` returns exactly `[constI64ElabTyped b lo lop li lc]` and the
store `constI64ElabFinalStore`. The proof composes merged interfaces:
* the frame setup (#9239);
* the cast dispatch at the one-root entry store, for each sign (#9225 and its negative
  counterpart);
* one production `seqWith` step;
* the function end's `checkValues`, cell 2 against the `i64` result cell 0.

**Output facts** (`constI64_valType_leaf`). In the final store, the `.int` leaf reads `i64` under
any type information.

**The full-output theorems, premise discharged.** `PipelineI64`'s `compileCore_constI64AstAt_of`
and `pipeline_constI64_of` assumed this elaboration fact. Here it is proved:
* `compileCore_constI64AstAt`: production `RoundTrip.compileCore (constI64AstAt b ls lc)` is
  `.ok (constI64 b)` at every location;
* `pipeline_constI64`: production `RoundTrip.pipeline (constI64 b) = .ok (constI64 b)` for every
  `b`. The pipeline is decompile, render, parse, then compile, at the parser's real locations.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Elab

/-- **The production `() → i64` function on a located `i64` literal body.** -/
theorem elabFuncWith_constI64 (refs : List (String × String × Bool)) (env : ModuleEnv)
    (b : BitVec 64) (lo lop li lc lf : Loc) :
    Elab.run env (elabFuncWith (configWith refs false) [] [.i64] [i64LitAt b lo lop li lc] lf
      none) = .ok ([constI64ElabTyped b lo lop li lc], constI64ElabFinalStore) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64BodyElab.elabFuncWith_constI64 refs env b lo lop li lc
    lf

/-- The literal leaf reads `i64` in the final store. -/
theorem constI64_valType_leaf (b : BitVec 64) (lo li : Loc) (info : TypeInfo) :
    Typing.valType? ⟨constI64ElabFinalStore, info⟩
      (typedI64Leaf b ⟨#[1], lo⟩ ⟨#[1], li⟩ {} {}) = some .i64 :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64BodyElab.valType_leaf b lo li info

/-- **The located compile-back of the `i64` constant**, with no premise. -/
theorem compileCore_constI64AstAt (b : BitVec 64) (ls : ConstLocs) (lc : Loc) :
    Decompile.RoundTrip.compileCore (constI64AstAt b ls lc) = .ok (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64BodyElab.compileCore_constI64AstAt b ls lc

/-- **The production `i64` constant round trip**, for every `b`, with no premise. -/
theorem pipeline_constI64 (b : BitVec 64) :
    Decompile.RoundTrip.pipeline (constI64 b) = .ok (constI64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.I64BodyElab.pipeline_constI64 b

end Silmaril.Wasm.Wax.Full.Decompile.Param
