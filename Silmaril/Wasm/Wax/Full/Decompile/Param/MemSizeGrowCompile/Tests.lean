module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile.Thms
meta import Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrow.Defs
meta import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
meta import Silmaril.Wasm.Wax.Full.Relocate.Defs
meta import Silmaril.Wasm.Wax.Full.Compile.Bridge.Codec.Defs

/-! # Indexed size and growth at real source locations -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile.Tests

open Silmaril.Wasm.Wax.Full MemSizeGrow

private def ms : List Wasm.MemoryType :=
  [⟨.i64, ⟨0, some 4⟩⟩, ⟨.i32, ⟨0, none⟩⟩, ⟨.i64, ⟨1, none⟩⟩]

private def nested : Chain := .grow ⟨2⟩ (.grow ⟨0⟩ (.size ⟨2⟩))

private theorem valid : ∀ mt ∈ ms, mt.Valid := by simp [ms]; decide

example := writer ms .i64 nested valid ⟨rfl, rfl, rfl⟩ (by constructor <;> cbv)

example : RoundTrip.pipeline (core ms .i32 (.size ⟨1⟩)) = .ok (core ms .i32 (.size ⟨1⟩)) :=
  pipeline ms .i32 (.size ⟨1⟩) valid rfl

/-- Shift all source spans, then pass the located parse directly to the compiler. -/
private meta def shifted (mems : List Wasm.MemoryType) (a : Wasm.AddrType) (e : Chain) : Bool := (do
  let p ← (parseString ("\n\n" ++ source mems a e)).toOption
  let w ← (RoundTrip.compileCore p).toOption
  return p != ast mems a e && relocModule Loc.dummy p == ast mems a e &&
    Bridge.moduleEq w (core mems a e)
  : Option Bool).getD false

#guard shifted [⟨.i32, ⟨0, none⟩⟩, ⟨.i32, ⟨1, some 2⟩⟩] .i32 (.grow ⟨1⟩ (.size ⟨0⟩))
#guard shifted [⟨.i64, ⟨0, none⟩⟩, ⟨.i32, ⟨1, none⟩⟩, ⟨.i64, ⟨1, some 3⟩⟩]
  .i64 (.grow ⟨2⟩ (.grow ⟨0⟩ (.size ⟨2⟩)))

-- Parsing succeeds in both cases. The located compiler must reject the missing
-- memory and the delta of the wrong width.
private meta def rejected (e : Chain) : Bool :=
  match parseString (source [⟨.i64, ⟨0, none⟩⟩, ⟨.i32, ⟨0, none⟩⟩] .i64 e) with
  | .ok p => !(RoundTrip.compileCore p).isOk
  | .error _ => false

#guard rejected (.size ⟨2⟩)
#guard rejected (.grow ⟨0⟩ (.size ⟨1⟩))

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemSizeGrowCompile.Tests
