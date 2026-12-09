module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatParse.Thms
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Readback
import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.Instructions

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

/-- **Abstract composition.** A function with no locals and a one-instruction leaf body whose
instruction syntax `body` the production parser reads back has the `FuncInverse` property. -/
theorem leafFunction_inverse {I : Text.Core.IdCtx} {type : TypeIdx} {i : Instr}
    {body : List Text.SExp} (hleaf : Leaf i) (hsyn : instructionSyntax? i = some body)
    (hparse : parseInstructions? body = some [i])
    (hft : ∃ ft, functionType? I type = some ft ∧ ft.params = [] ∧
      (I ++ { locals := List.replicate ft.params.length none }).Ok) :
    FuncInverse I ⟨type, [], [i]⟩ := by
  obtain ⟨ft, hft, hparams, hctx⟩ := hft
  have hi : indexSyntax? type = some (K (toString type.toNat)) ∧
      parseIndex? (k := .type_) (K (toString type.toNat)) = some type :=
    index_inverse type
  have hpyi : parseTypeUse? (L [K "type", K (toString type.toNat)]) = some type := by
    unfold parseTypeUse?
    rw [toList?_listOf]
    exact hi.2
  have htree : ∀ J, instructionTreeAt? J i = some body := by
    intro J
    change instructionTreeAtFuel? (instructionDepth i) J i = _
    rw [depth_leaf hleaf, treeAt_leaf hleaf 0 J]
    exact hsyn
  let y := L (K "func" :: L [K "type", K (toString type.toNat)] :: L [K "local"] :: body)
  refine ⟨y, ?_, ?_, ⟨_, by rw [toList?_listOf]⟩⟩
  · unfold functionSyntax?
    change (functionType? I type >>= fun ft => _) = some y
    rw [hft]
    have hctx' : (I ++ ({} : Text.Core.IdCtx)).Ok := by
      simpa [hparams] using hctx
    simp [hparams, hctx', hi.1, htree, y]
  · unfold parseFunction?
    rw [toList?_listOf]
    change ((do
      let typ ← parseTypeUse? (L [K "type", K (toString type.toNat)])
      let locals ← parseLocals? (L [K "local"])
      let body ← parseInstructions? body
      pure { type := typ, locals := locals, body := body }) =
      some (⟨type, [], [i]⟩ : Func))
    rw [hpyi]
    simp only [parseLocals?, toList?_listOf]
    rw [hparse]
    rfl

/-- The float constant's instruction syntax, read back by the production parser. -/
theorem floatConst_syntax (t : FloatType) (b : BitVec t.width) :
    ∃ body, instructionSyntax? (.floatConst t b) = some body ∧
      parseInstructions? body = some [.floatConst t b] := by
  cases t with
  | f32 => exact ⟨_, (f32Const_roundTrip b).1, (f32Const_roundTrip b).2⟩
  | f64 => exact ⟨_, (f64Const_roundTrip b).1, (f64Const_roundTrip b).2⟩

theorem floatConstFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : FloatConstFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, t, b, rs, rfl, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _) (exportsModule_typeDefinition
    (ims := ims) (ms := ms) (gs := gs) (fs := fs) (es := es) hx)
  obtain ⟨body, hsyn, hparse⟩ := floatConst_syntax t b
  exact leafFunction_inverse (.floatConst t b) hsyn hparse
    ⟨_, hft, rfl, ((anon_moduleContextAll _).append anon_noLocals).ok⟩

theorem floatConstFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : FloatConstFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, t, b, rs, rfl, hx⟩ := h
  refine ⟨⟨true, [], _, exportsModule_typeDefinition hx⟩, by simp [floatConstFunction, U32Len],
    fun i hi => ?_⟩
  have hi' : i ∈ [Instr.floatConst t b] := hi
  rw [List.mem_singleton] at hi'
  subst hi'
  exact .leaf (.floatConst t b)

theorem floatConstFunctionsExports_member {m : Wasm.Module} (h : FloatConstFunctionsExports m) :
    TypeImportsMemoriesGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl,
    fun f hmem => ⟨floatConstFunction_funcOK (hf f hmem),
      floatConstFunction_funcInverse (hf f hmem)⟩⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction
