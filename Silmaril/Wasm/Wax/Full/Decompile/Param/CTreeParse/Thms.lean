module

public import Silmaril.Proofs.Wasm.Wax.Full.Fragment.ParseGrammar
import all Init.Data.Range.Basic
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamManyParse
public import Silmaril.Wasm.Wax.Full.Relocate.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamCTreeParse

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Fragment.ParseGrammar.Proofs.GL
open Silmaril.Wasm.Wax.Full.Parse
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-- Production `Parse.expr` consumes a non-negative i32 literal leaf exactly, with arbitrary token
locations and suffix, under an explicit fuel bound. -/
theorem expr_i32_lit {ts : Array LToken} {i n : Nat} {b : BitVec 32} {u : Token}
    {r : List Token} (h : (KL ts).drop i = i32LitKinds b ++ u :: r)
    (hu : Stops 0 u) (hn : ¬ b.toInt < 0) :
    ∃ e, frun (expr ts (n + 2) 0 false) i =
      .ok ((e, .plain), i + 1) ∧
      relocInstr Loc.dummy e = litWax .i32 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i32_lit h hu hn

/-! The signed leaf uses the same arbitrary cursor and suffix contract. -/
theorem expr_i32_neg_lit {ts : Array LToken} {i n : Nat} {b : BitVec 32} {u : Token}
    {r : List Token} (h : (KL ts).drop i = i32NegLitKinds b ++ u :: r)
    (hu : Stops 0 u) (hn : b.toInt < 0) :
    ∃ e, frun (expr ts (n + 4) 0 false) i =
      .ok ((e, .plain), i + 2) ∧
      relocInstr Loc.dummy e = litWax .i32 b :=
  Proofs.Wasm.Wax.Full.Decompile.Param.CTreeParse.frun_i32_neg_lit h hu hn

end Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeParse
