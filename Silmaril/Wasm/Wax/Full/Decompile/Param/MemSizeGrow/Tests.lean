module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Thms
import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs
meta import Silmaril.Wasm.Wax.Full.Pipeline.Defs
meta import Silmaril.Wasm.Binary.Core.Canonical.Defs

/-! # Instances of the memory chain theorems and evaluated source/byte cycles -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Tests

open Silmaril.Wasm.Wax.Full

/-- Both binding premises have witnesses for every list of defined memories. -/
example (ms : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) (ht : e.Typed ms a) :=
  expression_roundTrip ms a e ht [] false
    { memories := (bindings ms).map fun (n, w) => (n, w, none, false) } {} rfl
    (by simp [Elab.Memory.Env.ofModule, List.map_map, Function.comp_def])
    { memories := space ms } rfl []

private def mems : List Wasm.MemoryType :=
  [⟨.i32, ⟨0, none⟩⟩, ⟨.i64, ⟨1, some 3⟩⟩, ⟨.i64, ⟨0, none⟩⟩]

private def nested : Chain := .grow ⟨2⟩ (.grow ⟨1⟩ (.size ⟨2⟩))

example := bytes_output mems .i64 nested
  (by simp [mems]; decide) (by exact ⟨rfl, rfl, rfl⟩) (by constructor <;> cbv)

/-- Exercise the module drivers and plain Wax writer beyond the proved expression path.
Appending an empty custom section named x changes the input bytes but preserves the module. -/
private meta def cycle (mems : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) : Bool := (do
  let m := core mems a e
  let w ← (RoundTrip.pipeline m).toOption
  let bs ← (Wasm.Binaryen.Exe.encodeModule? m).toOption
  let input := ByteArray.mk (bs ++ [0, 2, 1, 0x78]).toArray
  let d ← (Convert.decompileBytes input).toOption
  let src ← (Render.render d).toOption
  let compiled ← (Pipeline.compile {} src.toUTF8).toOption
  let w' ← Wasm.Binary.Core.decode? compiled
  let plain ← (Bridge.encodeCore w').toOption
  return Bridge.moduleEq w m && src == source mems a e && Bridge.moduleEq w' m &&
    bs == fileBytes mems a e && plain.data.toList == bs && plain != input &&
    Wasm.Binary.Core.canonical? input == some bs && Wasm.Binary.Core.canonical? compiled == some bs
  : Option Bool).getD false

#guard cycle mems .i32 (.size ⟨0⟩)
#guard cycle mems .i32 (.grow ⟨0⟩ (.size ⟨0⟩))
#guard cycle mems .i64 nested
-- Index 128 crosses the one-byte LEB128 boundary.
#guard cycle (List.replicate 129 ⟨.i32, ⟨0, none⟩⟩) .i32 (.grow ⟨127⟩ (.size ⟨128⟩))

/-- An absent index or mixed-width grow fails at production input validation. -/
private meta def invalid (mems : List Wasm.MemoryType) (e : Chain) : Bool :=
  match Convert.decompile (core mems .i64 e) with
  | .error (.input .invalid) => true
  | _ => false

#guard invalid mems (.size ⟨3⟩)
#guard invalid mems (.grow ⟨1⟩ (.size ⟨0⟩))

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Tests
