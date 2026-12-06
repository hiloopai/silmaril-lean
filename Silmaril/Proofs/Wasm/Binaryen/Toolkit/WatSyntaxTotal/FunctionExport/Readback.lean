module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ExportModule.Readback
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Thms

@[expose] public section

/-! # Discharging `FuncInverse` for defined `i32.const` functions

`functionType?_exact` resolves a function type index to the exact function type of the module.
With it, #8418's public `function_parser_inverse` gives
`FuncInverse (moduleContextAll M) (i32ConstFunction x b)` in #8416's composed module `M`, and
`FuncOK` holds independently; so `I32ConstFunctionsExports` is included in
`TypeImportsMemoriesGlobalsFuncsExports` and inherits its read-back theorems unconditionally.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text

/-- The context resolves a function type index to the module's exact function type. -/
theorem functionType?_exact {m : Wasm.Module} {I : Text.Core.IdCtx}
    (hI : I.typedefs = groupDefs m.types) {y : TypeIdx} {fin : Bool} {sups : List TypeIdx}
    {ft : FuncType} (h : m.typeDefinitions[y.toNat]? = some ⟨fin, sups, .func ft⟩) :
    functionType? I y = some ft := by
  obtain ⟨rt, n, h1, h2⟩ := groupDefs_get m.types y.toNat _ h
  unfold functionType?
  rw [hI, h1]
  simp [h2]

theorem anon_noLocals : Anon ({ locals := List.replicate 0 none } : Text.Core.IdCtx) := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp⟩

theorem exportsModule_typeDefinition {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {x : TypeIdx}
    {rs : List ValType} (hx : ds[x.toNat]? = some ([], rs)) :
    (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es).typeDefinitions[x.toNat]? =
      some ⟨true, [], .func { params := [], results := rs }⟩ := by
  have h := typeImportModule_typeDefinitions ds []
  change (typeImportModule ds []).typeDefinitions[x.toNat]? = _
  rw [h, List.getElem?_map, hx]
  rfl

theorem i32ConstFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I32ConstFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, b, rs, rfl, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _) (exportsModule_typeDefinition
    (ims := ims) (ms := ms) (gs := gs) (fs := fs) (es := es) hx)
  exact function_parser_inverse ⟨_, hft, rfl,
    ((anon_moduleContextAll _).append anon_noLocals).ok⟩

theorem i32ConstFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : I32ConstFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, b, rs, rfl, hx⟩ := h
  refine ⟨⟨true, [], _, exportsModule_typeDefinition hx⟩, by simp [i32ConstFunction, U32Len],
    fun i hi => ?_⟩
  have hi' : i ∈ [Instr.intConst IntType.i32 b] := hi
  rw [List.mem_singleton] at hi'
  subst hi'
  exact .leaf (.intConst .i32 b)

/-- **Discharge.** `I32ConstFunctionsExports` is included in #8416's subprofile, with every
function condition proved. -/
theorem i32ConstFunctionsExports_member {m : Wasm.Module} (h : I32ConstFunctionsExports m) :
    TypeImportsMemoriesGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl,
    fun f hmem => ⟨i32ConstFunction_funcOK (hf f hmem), i32ConstFunction_funcInverse (hf f hmem)⟩⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
