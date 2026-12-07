module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Thms

@[expose] public section

/-! # Proofs: exported integer-constant modules are in `StraightFunctionsExports`

The witnesses are:
* one numeric declaration `([], [t])`;
* no imports, no memories and no globals;
* one `StraightFunctionIn` function (no locals, body `t.const b`, a `NumStraightInstr`, of declared
  type `0`, with no parameters);
* the export `"run"` of function `0`.

`constModule (.num (.int t)) (.intConst t b)` is `typeImportsMemoriesGlobalsFuncsExportsModule` of
these by `rfl`, for both integer types and every bit pattern.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem intConstModule_member (t : IntType) (b : BitVec t.width) :
    StraightFunctionsExports (constModule (.num (.int t)) (.intConst t b)) := by
  refine ⟨[([], [.num (.int t)])], [], [], [],
    [⟨⟨⟨0, by decide⟩⟩, [], [.intConst t b]⟩], [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩],
    ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro d hd
    rcases List.mem_singleton.mp hd with rfl
    refine ⟨fun x hx => by simp at hx, fun x hx => ?_, by simp, by simp⟩
    rcases List.mem_singleton.mp hx with rfl
    cases t
    · exact .i32
    · exact .i64
  · intro im him; simp at him
  · intro mt hmt; simp at hmt
  · intro g hg; simp at hg
  · intro f hf
    rcases List.mem_singleton.mp hf with rfl
    refine ⟨rfl, ?_, ⟨[ValType.num (.int t)], rfl⟩⟩
    intro i hi
    rcases List.mem_singleton.mp hi with rfl
    exact .intConst t b
  · intro e he
    rcases List.mem_singleton.mp he with rfl
    exact ⟨by decide, trivial⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumWat
