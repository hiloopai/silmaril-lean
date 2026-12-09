module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.TypeList.Defs

/-! # Ordered type-list round trip: witnesses

Two distinct function types, in order, and the empty module. Each has a kernel-checked round
trip theorem; `#guard` pins the exact rendered text and the order of the types read back. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.TypeListExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

/-- `(type (func (param i32 f64) (result i64)))` followed by
`(type (func (param f32) (result i32 f64)))`. -/
def twoTypes : Wasm.Module :=
  numericTypesModule
    [([.num (.int .i32), .num (.float .f64)], [.num (.int .i64)]),
     ([.num (.float .f32)], [.num (.int .i32), .num (.float .f64)])]

theorem twoTypes_numericTypeList : NumericTypeList twoTypes := by
  refine ⟨_, ?_, rfl⟩
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · refine ⟨?_, ?_, by decide, by decide⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .i32
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .f64
      simp at ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .i64
      simp at ht
  rcases List.mem_cons.mp hd with rfl | hd
  · refine ⟨?_, ?_, by decide, by decide⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .f32
      simp at ht
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .i32
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .f64
      simp at ht
  simp at hd

/-- Kernel-checked round trip through rendered WAT text. -/
theorem twoTypes_canonicalReadback : canonicalReadback? twoTypes = some twoTypes :=
  numericTypeList_canonicalReadback twoTypes_numericTypeList

theorem empty_canonicalReadback : canonicalReadback? (numericTypesModule []) =
    some (numericTypesModule []) :=
  numericTypeList_canonicalReadback ⟨[], by simp, rfl⟩

/- Executable pins: exact rendered text, the lexer's reproduction of the canonical tree, and
the types read back in their original order. -/
#guard (moduleSyntax? twoTypes).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param i32 f64) (result i64))) " ++
    "(type (func (param f32) (result i32 f64))))")
#guard Formats.SExpEncoding.Wat.sexpWatFullExec? .core3
    ("(module (type (func (param i32 f64) (result i64))) " ++
      "(type (func (param f32) (result i32 f64))))") == moduleSyntax? twoTypes
#guard (canonicalReadback? twoTypes).map (·.types) == some twoTypes.types
#guard (canonicalReadback? twoTypes).map (·.types) != some twoTypes.types.reverse
#guard ((canonicalReadback? twoTypes).bind moduleSyntax?).isSome &&
  (canonicalReadback? twoTypes).bind moduleSyntax? == moduleSyntax? twoTypes
#guard (moduleSyntax? (numericTypesModule [])).bind Binaryen.Toolkit.renderWatDocument? ==
  some "(module)"

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.TypeListExample
