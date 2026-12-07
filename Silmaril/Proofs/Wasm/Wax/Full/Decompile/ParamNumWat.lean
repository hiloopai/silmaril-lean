module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.StraightBody.Thms

@[expose] public section

/-! # Proofs: exported constant modules are in `StraightFunctionsExports`

`constModule_member` is the one membership proof, for any `NumVal` result type `vt` and any
`NumStraightInstr` body instruction `c`. The witnesses are:
* one numeric declaration `([], [vt])`;
* no imports, no memories and no globals;
* one `StraightFunctionIn` function (no locals, body `c`, of declared type `0`, with no
  parameters);
* the export `"run"` of function `0`.

`constModule vt c` is `typeImportsMemoriesGlobalsFuncsExportsModule` of these by `rfl`.
`intConstModule_member` and `floatConstModule_member` are its integer and float instances: every
bit pattern, since `NumStraightInstr.intConst` and `.floatConst` hold for every `b`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Wax.Full.Decompile.Param

theorem constModule_member (vt : ValType) (c : Instr) (hv : NumVal vt)
    (hc : NumStraightInstr c) : StraightFunctionsExports (constModule vt c) := by
  refine ⟨[([], [vt])], [], [], [], [⟨⟨⟨0, by decide⟩⟩, [], [c]⟩],
    [⟨"run", .func ⟨⟨0, by decide⟩⟩⟩], ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro d hd
    rcases List.mem_singleton.mp hd with rfl
    refine ⟨fun x hx => by simp at hx, fun x hx => ?_, by simp, by simp⟩
    rcases List.mem_singleton.mp hx with rfl
    exact hv
  · intro im him; simp at him
  · intro mt hmt; simp at hmt
  · intro g hg; simp at hg
  · intro f hf
    rcases List.mem_singleton.mp hf with rfl
    refine ⟨rfl, ?_, ⟨[vt], rfl⟩⟩
    intro i hi
    rcases List.mem_singleton.mp hi with rfl
    exact hc
  · intro e he
    rcases List.mem_singleton.mp he with rfl
    exact ⟨by decide, trivial⟩

theorem intConstModule_member (t : IntType) (b : BitVec t.width) :
    StraightFunctionsExports (constModule (.num (.int t)) (.intConst t b)) :=
  constModule_member _ _ (by cases t <;> constructor) (.intConst t b)

theorem floatConstModule_member (t : FloatType) (b : BitVec t.width) :
    StraightFunctionsExports (constModule (.num (.float t)) (.floatConst t b)) :=
  constModule_member _ _ (by cases t <;> constructor) (.floatConst t b)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.NumWat
