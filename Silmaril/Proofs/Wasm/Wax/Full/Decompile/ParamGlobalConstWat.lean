module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Thms

@[expose] public section

/-! # Proofs: the immutable `i32` constant-global module is in `CallFunctionsExports`

The witnesses are:
* one numeric declaration `([], [i32])`;
* no imports and no memories;
* one `NumConstGlobal` global (`const i32`, initializer `i32.const b`);
* one `CallFunctionIn` function (no locals, body `global.get 0`, a `CallInstr`, of declared type
  `0`);
* the export `"run"` of function `0`.

`gConstI32 b` is `typeImportsMemoriesGlobalsFuncsExportsModule` of these by `rfl`, so no
normalization is needed.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem gConstI32_member (b : BitVec 32) : CallFunctionsExports (gConstI32 b) := by
  refine ⟨[([], [.num (.int .i32)])], [], [], [⟨⟨.const, .num (.int .i32)⟩, [.intConst .i32 b]⟩],
    [⟨⟨⟨0, by decide⟩⟩, [], [.globalGet ⟨⟨0, by decide⟩⟩]⟩], [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩],
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro d hd
    simp only [List.mem_singleton] at hd
    subst hd
    refine ⟨fun t ht => by simp at ht, fun t ht => ?_, by decide, by decide⟩
    simp only [List.mem_singleton] at ht
    subst ht
    exact .i32
  · intro im him; simp at him
  · intro mt hmt; simp at hmt
  · intro g hg
    simp only [List.mem_singleton] at hg
    subst hg
    exact .inl ⟨rfl, b, rfl⟩
  · intro f hf
    simp only [List.mem_singleton] at hf
    subst hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht; simp at ht
    · decide
    · intro i hi
      rcases List.mem_singleton.mp hi with rfl
      exact .globalGet _
    · exact ⟨[], [ValType.num (.int .i32)], rfl⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact ⟨by decide, trivial⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.GlobalConstWat
