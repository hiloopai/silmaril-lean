module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamFloatCompile

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem lowerAt_float_f32
    (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (s : String) (a : Annot) (h : Hints)
    (hh : Lower.Hints.isEmpty h = true)
    (hT : T.valType? (.mk (.float s) a h) = some .f32) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.float s) a h)).run T).run st =
      .ok ([.const (.f32 s)], st) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatCompile.lowerAt_float_f32 lanes n T st s a h hh hT

theorem compileCore_constF32_of
    (b : BitVec 32) (w : Target.Text.Module)
    (hL : Lower.lowerModule (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok w)
    (hR : resolveToCore w = .ok (constF32 b)) :
    RoundTrip.compileCore (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok (constF32 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatCompile.compileCore_constF32_of b w hL hR

theorem compileCore_constF64_of
    (b : BitVec 64) (w : Target.Text.Module)
    (hL : Lower.lowerModule (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok w)
    (hR : resolveToCore w = .ok (constF64 b)) :
    RoundTrip.compileCore (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok (constF64 b) :=
  Proofs.Wasm.Wax.Full.Decompile.Param.FloatCompile.compileCore_constF64_of b w hL hR

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile
