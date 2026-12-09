module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.I64Function.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumGlobalExport.Readback
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Readback

@[expose] public section

/-! # Read-back of defined `i64.const` functions

The instruction inverse is #8592's (`i64Const_parse`, and `bitsSyntax?_eq` for the builder);
the function inverse is the float lane's generic `FloatFunction.leafFunction_inverse`; the module
read-back is #8595's `ReadbackGlobalsFuncsExports`, so no dispatch is restated.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem i64Const_syntax (b : BitVec IntType.i64.width) :
    instructionSyntax? (.intConst .i64 b) = some [K "i64.const", K (toString b.toNat)] := by
  change (bitsSyntax? (width := IntType.i64.width) b >>= fun x =>
    pure [K "i64.const", x]) = _
  rw [bitsSyntax?_eq (width := IntType.i64.width) b]
  rfl

theorem i64ConstFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I64ConstFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, b, rs, rfl, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _) (exportsModule_typeDefinition
    (ims := ims) (ms := ms) (gs := gs) (fs := fs) (es := es) hx)
  exact FloatFunction.leafFunction_inverse (.intConst .i64 b) (i64Const_syntax b)
    (i64Const_parse b) ⟨_, hft, rfl, ((anon_moduleContextAll _).append anon_noLocals).ok⟩

theorem i64ConstFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I64ConstFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, b, rs, rfl, hx⟩ := h
  refine ⟨⟨true, [], _, exportsModule_typeDefinition hx⟩, by simp [i64ConstFunction, U32Len],
    fun i hi => ?_⟩
  have hi' : i ∈ [Instr.intConst IntType.i64 b] := hi
  rw [List.mem_singleton] at hi'
  subst hi'
  exact .leaf (.intConst .i64 b)

theorem numConstFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : NumConstFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  rcases h with (h | h) | h
  · exact i32ConstFunction_funcInverse h
  · exact FloatFunction.floatConstFunction_funcInverse h
  · exact i64ConstFunction_funcInverse h

theorem numConstFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : NumConstFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  rcases h with (h | h) | h
  · exact i32ConstFunction_funcOK h
  · exact FloatFunction.floatConstFunction_funcOK h
  · exact i64ConstFunction_funcOK h

theorem numFunctionsExports_member {m : Wasm.Module} (h : NumFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨numConstFunction_funcOK (hf f hmem),
      numConstFunction_funcInverse (hf f hmem)⟩⟩

/-- #8595's instance is included. -/
theorem numFunctionsExports_of_numConst {m : Wasm.Module} (h : NumConstFunctionsExports m) :
    NumFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun f hmem => .inl (hf f hmem), he, rfl⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
