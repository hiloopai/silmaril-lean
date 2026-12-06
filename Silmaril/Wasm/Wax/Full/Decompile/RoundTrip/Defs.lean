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

def isSingleI32Const (m : Wasm.Module) : Bool :=
  m.types == [⟨[⟨true, [], .func ⟨[], [i32]⟩⟩]⟩] &&
    m.imports.isEmpty && m.tags.isEmpty && m.globals.isEmpty && m.memories.isEmpty &&
    m.tables.isEmpty && m.data.isEmpty && m.elems.isEmpty && m.start.isNone &&
    (match m.funcs with
    | [f] => f.type.toNat == 0 && f.locals.isEmpty &&
        (match f.body with
        | [.intConst .i32 b] => b == BitVec.ofNat 32 7
        | _ => false)
    | _ => false) &&
    (match m.exports with
    | [⟨"run", .func f⟩] => f.toNat == 0
    | _ => false)

def compileCore (m : Module Loc) : Except String Wasm.Module := do
  let t ← Lower.lowerModule m
  let o ← Resolve.module_ {} t
  match Bridge.toCoreModule o.payload with
  | .ok (w, _) => pure w
  | .error _ => throw "resolved module is outside the Core projection"

def sourcePrefix (m : Wasm.Module) : Except String (Module Loc) := do
  let d ← Convert.decompile m |>.mapError (fun _ => "decompile rejected the module")
  let s ← Render.render d |>.mapError (fun _ => "render rejected the AST")
  Full.parseString s |>.mapError (fun _ => "the full parser rejected rendered Wax")

def pipeline (m : Wasm.Module) : Except String Wasm.Module := do
  let p ← sourcePrefix m
  compileCore p

def pipelineExact : Bool :=
  match pipeline singleI32Const with
  | .ok m => isSingleI32Const m
  | .error _ => false

end Silmaril.Wasm.Wax.Full.Decompile.RoundTrip
