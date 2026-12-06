module

public import Silmaril.Wasm.Wax.Full.Decompile.Convert.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs
public import Silmaril.Wasm.Wax.Full.Parse.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Lower.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Text.Resolve.Module.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Defs

@[expose] public section

/-! # A named first round-trip profile

This module composes the production decompiler, renderer, full parser, lowerer, resolver and
Core projection. It deliberately stops before WAT rendering and binary encoding. The profile is
the single exported `() → i32` function whose body is one `i32.const`, so its inhabitants are
specified structurally rather than by whether the pipeline succeeds.
-/

namespace Silmaril.Wasm.Wax.Full.Decompile.RoundTrip

open Silmaril.Wasm
open Silmaril.Wasm.Wax.Full

def i32 : Wasm.ValType := .num (.int .i32)

def singleI32Const : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], [i32]⟩⟩]⟩]
    funcs := [Wasm.Func.mk ⟨⟨0, by decide⟩⟩ [] [.intConst .i32 (BitVec.ofNat 32 7)]]
    exports := [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩] }

def SingleI32Const (m : Wasm.Module) : Prop := m = singleI32Const

def compileCore (m : Module Loc) : Except String Wasm.Module := do
  let t ← Lower.lowerModule m
  let o ← Resolve.module_ {} t
  match Bridge.toCoreModule o.payload with
  | .ok (w, _) => pure w
  | .error _ => throw "resolved module is outside the Core projection"

def pipeline (m : Wasm.Module) : Except String Wasm.Module := do
  let d ← Convert.decompile m |>.mapError (fun _ => "decompile rejected the module")
  let s ← Render.render d |>.mapError (fun _ => "render rejected the AST")
  let p ← Full.parseString s |>.mapError (fun _ => "the full parser rejected rendered Wax")
  compileCore p

def pipelineStages (m : Wasm.Module) : Bool :=
  match Convert.decompile m with
  | .error _ => false
  | .ok d => match Render.render d with
    | .error _ => false
    | .ok s => match Full.parseString s with
      | .error _ => false
      | .ok p => match Lower.lowerModule p with
        | .error _ => false
        | .ok t => (Resolve.module_ {} t).isOk

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
