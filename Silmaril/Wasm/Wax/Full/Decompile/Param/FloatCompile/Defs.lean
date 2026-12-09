module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FloatModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.Compile.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.NumFinite.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesLowerBody.Defs

@[expose] public section

/-! # Conditional production compile-back for float constants

The parse and spelling contracts cover every `f32` and `f64` bit pattern, including signed zero,
infinities and NaN payloads. This topic keeps lowering success explicit. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile

open Silmaril.Wasm.Wax.Full
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

def floatConstLowered32 (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.f32] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.f32] })
          []
          [.const (.f32 s)]
          ["run"]
          none ] }

def floatConstLowered64 (s : String) : Target.Text.Module :=
  { name := none
    fields :=
      [ .types #[(some "t_0",
          { typ := .func { params := #[], results := #[.f64] },
            supertype := none, final := true, descriptor := none, describes := none })],
        .func (some "f_0")
          (some (.id "t_0"), some { params := #[], results := #[.f64] })
          []
          [.const (.f64 s)]
          ["run"]
          none ] }

end Silmaril.Wasm.Wax.Full.Decompile.Param.FloatCompile
