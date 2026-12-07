module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile.Defs

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatCompile

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Lower
open Silmaril.Wasm.Wax.Full.Elab
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile

theorem lowerAt_float_f32
    (lanes : List LowerLane) (n : Nat) (T : Typing) (st : LState)
    (s : String) (a : Annot) (h : Hints)
    (hh : Lower.Hints.isEmpty h = true)
    (hT : T.valType? (.mk (.float s) a h) = some .f32) :
    ((Lower.lowerAt lanes (n + 1) (.mk (.float s) a h)).run T).run st =
      .ok ([.const (.f32 s)], st) := by
  simp only [Lower.lowerAt, Lower.lowerDescWith, Instr.desc, Lower.operandType,
    Lower.attachHintsLast, Instr.hints, hh, ite_true]
  simp [ReaderT.run, read, MonadReader.read, MonadReaderOf.read, ReaderT.read,
    bind, ReaderT.bind, StateT.bind, pure, ReaderT.pure, StateT.pure,
    StateT.run, Except.bind, Except.pure, hT, Lower.const, Lower.liftE,
    readThe]

/-- Production `compileCore` composition for an `f32` literal, with successful lowering and
resolution supplied as explicit witnesses. -/
theorem compileCore_constF32_of
    (b : BitVec 32) (w : Target.Text.Module)
    (hL : Lower.lowerModule (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok w)
    (hR : resolveToCore w = .ok (constF32 b)) :
    RoundTrip.compileCore (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok (constF32 b) := by
  rw [compileCore_eq, hL]
  simpa [hR]

/-- Production `compileCore` composition for an `f64` literal, with successful lowering and
resolution supplied as explicit witnesses. -/
theorem compileCore_constF64_of
    (b : BitVec 64) (w : Target.Text.Module)
    (hL : Lower.lowerModule (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok w)
    (hR : resolveToCore w = .ok (constF64 b)) :
    RoundTrip.compileCore (constModuleAst .f64 (Convert.floatLit .f64 b)) = .ok (constF64 b) := by
  rw [compileCore_eq, hL]
  simpa [hR]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatCompile
