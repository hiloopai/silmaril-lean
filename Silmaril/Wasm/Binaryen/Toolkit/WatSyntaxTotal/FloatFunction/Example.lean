module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Thms
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Readback
public meta import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Defs

/-! # Exported float-constant functions: witness

Two types `(result f32)` and `(result f64)`; functions returning the f32 NaN with sign set and
payload 1 (`0xFF800001`) and f64 negative zero; and exports of both. The read-back theorem is
kernel-checked; `#guard` checks the executable pipeline on the same module. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.FloatFunctionExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl := [([], [.num (.float .f32)]), ([], [.num (.float .f64)])]

def funcs : List Func :=
  [floatConstFunction ⟨⟨0, by decide⟩⟩ .f32 (0xFF800001 : BitVec 32),
   floatConstFunction ⟨⟨1, by decide⟩⟩ .f64 (0x8000000000000000 : BitVec 64)]

def exports : List Export :=
  [⟨"nan", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"negzero", .func ⟨⟨1, by decide⟩⟩⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls [] [] [] funcs exports

theorem module_member : FloatConstFunctionsExports module := by
  refine ⟨decls, [], [], [], funcs, exports, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨by simp, ?_, by decide, by decide⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .f32
      simp at ht
    rcases List.mem_cons.mp hd with rfl | hd
    · refine ⟨by simp, ?_, by decide, by decide⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .f64
      simp at ht
    simp at hd
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_, _, _, _, rfl, rfl⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_, _, _, _, rfl, rfl⟩
    simp at hf
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨by decide, trivial⟩
    simp at he

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  floatConstFunctionsExports_canonicalReadback module_member

#guard (moduleSyntax? module).bind Binaryen.Toolkit.renderWatDocument? ==
  some ("(module (type (func (param) (result f32))) (type (func (param) (result f64))) " ++
    "(func (type 0) (local) f32.const -nan:0x1) (func (type 1) (local) f64.const -0x0p+0) " ++
    "(export \"nan\" (func 0)) (export \"negzero\" (func 1)))")

#guard (canonicalReadback? module).isSome

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.FloatFunctionExample
