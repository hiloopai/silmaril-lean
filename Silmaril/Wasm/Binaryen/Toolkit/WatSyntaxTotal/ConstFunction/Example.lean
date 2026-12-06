module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction.Thms

/-! # Mixed constant functions: kernel witness

One shared type list (`() → i32`, `() → f32`, `() → f64`), three functions with an i32, an f32 and
an f64 constant body, and one export list naming all three. The read-back theorem is
kernel-checked; this is a non-vacuity witness for the profile, not a compiler fixture. -/

@[expose] public section

namespace Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ConstFunctionExample

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

def decls : List NumericDecl :=
  [([], [.num (.int .i32)]), ([], [.num (.float .f32)]), ([], [.num (.float .f64)])]

def funcs : List Func :=
  [i32ConstFunction ⟨⟨0, by decide⟩⟩ 7,
   floatConstFunction ⟨⟨1, by decide⟩⟩ .f32 (0x7FC00000 : BitVec 32),
   floatConstFunction ⟨⟨2, by decide⟩⟩ .f64 (0x3FF8000000000000 : BitVec 64)]

def exports : List Export :=
  [⟨"seven", .func ⟨⟨0, by decide⟩⟩⟩, ⟨"nan", .func ⟨⟨1, by decide⟩⟩⟩,
   ⟨"one_half", .func ⟨⟨2, by decide⟩⟩⟩]

def module : Wasm.Module :=
  typeImportsMemoriesGlobalsFuncsExportsModule decls [] [] [] funcs exports

theorem module_member : ConstFunctionsExports module := by
  refine ⟨decls, [], [], [], funcs, exports, ?_, by simp, by simp, by simp, ?_, ?_, rfl⟩
  · intro d hd
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .i32, by decide, by decide⟩
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .f32, by decide, by decide⟩
    · exact ⟨by simp, fun t ht => by simp at ht; subst ht; exact .f64, by decide, by decide⟩
  · intro f hf
    simp only [funcs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact .inl ⟨_, _, _, rfl, rfl⟩
    · exact .inr ⟨_, _, _, _, rfl, rfl⟩
    · exact .inr ⟨_, _, _, _, rfl, rfl⟩
  · intro e he
    simp only [exports, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨by decide, trivial⟩

/-- Kernel-checked round trip through rendered WAT text. -/
theorem module_canonicalReadback : canonicalReadback? module = some module :=
  constFunctionsExports_canonicalReadback module_member

end Silmaril.Wasm.Binaryen.Toolkit.Wat.Total.ConstFunctionExample
