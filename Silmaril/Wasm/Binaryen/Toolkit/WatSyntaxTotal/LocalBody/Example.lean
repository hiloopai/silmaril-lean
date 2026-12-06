module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.LocalBody.Defs

/-! # Parameters, locals and local access: witnesses

`module` is the module Wax's `compileWat` output reads as (`Wax.Full.CoreWat.Local`). Wax names
parameters and locals (`$a`, `$b`, `$x`); in Core they are anonymous, parameters first:

* `(i32, i32) → i32`, no locals: `local.get 0 local.get 1 i32.add`;
* `(i64) → i64`, one `i64` local (index 1):
  `local.get 0 i64.const 0x8000000000000000 i64.mul local.set 1 local.get 1 local.get 1 i64.add`;
* `(f64) → f64`, one `f64` local (index 1):
  `local.get 0 f64.const -0.0 f64.sub local.set 1 local.get 1 local.get 0 f64.mul`.

`teeModule` adds `local.tee`, which these Wax bodies do not emit, with two `i32` locals. Kernel
theorems give the round trip through canonical Core WAT with exact `Core` equality; `#guard` pins
the rendered text, the locals and each body. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.LocalBodyExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- Anonymous local index `n`. -/
abbrev loc (n : Nat) (h : n < 2 ^ 32 := by decide) : LocalIdx := ⟨⟨n, h⟩⟩

def decls : List NumericDecl :=
  [([.num (.int .i32), .num (.int .i32)], [.num (.int .i32)]),
   ([.num (.int .i64)], [.num (.int .i64)]),
   ([.num (.float .f64)], [.num (.float .f64)])]

def funcs : List Func :=
  [⟨⟨⟨0, by decide⟩⟩, [], [.localGet (loc 0), .localGet (loc 1), .intBinOp .i32 .add]⟩,
   ⟨⟨⟨1, by decide⟩⟩, [.num (.int .i64)],
     [.localGet (loc 0), .intConst .i64 0x8000000000000000, .intBinOp .i64 .mul,
      .localSet (loc 1), .localGet (loc 1), .localGet (loc 1), .intBinOp .i64 .add]⟩,
   ⟨⟨⟨2, by decide⟩⟩, [.num (.float .f64)],
     [.localGet (loc 0), .floatConst .f64 0x8000000000000000, .floatBinOp .f64 .sub,
      .localSet (loc 1), .localGet (loc 1), .localGet (loc 0), .floatBinOp .f64 .mul]⟩]

def exports : List Export :=
  [⟨"add", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"twice", .func ⟨⟨1, by decide⟩⟩⟩,
   ⟨"g", .func ⟨⟨2, by decide⟩⟩⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls [] [] [] funcs exports

theorem module_member : LocalFunctionsExports module := by
  refine ⟨decls, [], [], [], funcs, exports, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
        simp at ht <;> subst ht <;> exact .i32
    · refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
        simp at ht <;> subst ht <;> exact .i64
    · refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
        simp at ht <;> subst ht <;> exact .f64
  · intro f hf
    simp only [funcs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · refine ⟨fun t ht => by simp at ht, by simp, fun i hi => ?_, _, _, rfl⟩
      change _ ∈ [_, _, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;>
        first | exact .num (.intBinOp _ _) | exact .localGet _
    · refine ⟨fun t ht => ?_, by simp, fun i hi => ?_, _, _, rfl⟩
      · change _ ∈ [_] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        exact .i64
      · change _ ∈ [_, _, _, _, _, _, _] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact .num (.intConst _ _) | exact .num (.intBinOp _ _)
          | exact .localGet _ | exact .localSet _
    · refine ⟨fun t ht => ?_, by simp, fun i hi => ?_, _, _, rfl⟩
      · change _ ∈ [_] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        exact .f64
      · change _ ∈ [_, _, _, _, _, _, _] at hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | exact .num (.floatConst _ _) | exact .num (.floatBinOp _ _)
          | exact .localGet _ | exact .localSet _
  · intro e he
    simp only [exports, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  localFunctionsExports_canonicalReadback module_member

/-- `(i32) → i32` with two `i32` locals: `local.get 0 local.tee 1 local.tee 2 i32.mul`. -/
def teeModule : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule [([.num (.int .i32)], [.num (.int .i32)])] [] [] []
    [⟨⟨⟨0, by decide⟩⟩, [.num (.int .i32), .num (.int .i32)],
      [.localGet (loc 0), .localTee (loc 1), .localTee (loc 2), .intBinOp .i32 .mul]⟩]
    [⟨"tee", .func ⟨⟨0, by decide⟩⟩⟩]

theorem teeModule_member : LocalFunctionsExports teeModule := by
  refine ⟨_, [], [], [], _, _, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    subst hd
    refine ⟨fun t ht => ?_, fun t ht => ?_, by decide, by decide⟩ <;>
      simp at ht <;> subst ht <;> exact .i32
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    subst hf
    refine ⟨fun t ht => ?_, by simp, fun i hi => ?_, _, _, rfl⟩
    · change _ ∈ [_, _] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> exact .i32
    · change _ ∈ [_, _, _, _] at hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;>
        first | exact .num (.intBinOp _ _) | exact .localGet _ | exact .localTee _
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, trivial⟩

theorem teeModule_canonicalReadback : canonicalReadback? teeModule = some teeModule :=
  localFunctionsExports_canonicalReadback teeModule_member

/-- An instruction's tag and immediate, for the pins below (`Instr` has no `BEq`). -/
def instrPin : Instr → String
  | .intConst .i32 b => s!"i32 {b.toNat}"
  | .intConst .i64 b => s!"i64 {b.toNat}"
  | .floatConst .f32 b => s!"f32 {b.toNat}"
  | .floatConst .f64 b => s!"f64 {b.toNat}"
  | .localGet x => s!"get {x.toNat}"
  | .localSet x => s!"set {x.toNat}"
  | .localTee x => s!"tee {x.toNat}"
  | i => (Text.Core.nullaryName i).getD "?"

/- Executable pins. -/
#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32 i32) (result i32))) " ++
    "(type (func (param i64) (result i64))) (type (func (param f64) (result f64))) " ++
    "(func (type 0) (local) local.get 0 local.get 1 i32.add) " ++
    "(func (type 1) (local i64) local.get 0 i64.const 9223372036854775808 i64.mul " ++
    "local.set 1 local.get 1 local.get 1 i64.add) " ++
    "(func (type 2) (local f64) local.get 0 f64.const -0x0p+0 f64.sub local.set 1 " ++
    "local.get 1 local.get 0 f64.mul) " ++
    "(export \"add\" (func 0)) (export \"twice\" (func 1)) (export \"g\" (func 2)))")
#guard (canonicalReadback? module).map (·.funcs.map (·.locals)) == some (funcs.map (·.locals))
#guard (canonicalReadback? module).map (·.funcs.map (·.body.map instrPin)) ==
  some [["get 0", "get 1", "i32.add"],
    ["get 0", "i64 9223372036854775808", "i64.mul", "set 1", "get 1", "get 1", "i64.add"],
    ["get 0", "f64 9223372036854775808", "f64.sub", "set 1", "get 1", "get 0", "f64.mul"]]
#guard (canonicalReadback? module).map (·.exports) == some exports
#guard (moduleSyntax? teeModule).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32) (result i32))) " ++
    "(func (type 0) (local i32 i32) local.get 0 local.tee 1 local.tee 2 i32.mul) " ++
    "(export \"tee\" (func 0)))")
#guard (canonicalReadback? teeModule).map (·.funcs.map (·.body.map instrPin)) ==
  some [["get 0", "tee 1", "tee 2", "i32.mul"]]

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.LocalBodyExample
