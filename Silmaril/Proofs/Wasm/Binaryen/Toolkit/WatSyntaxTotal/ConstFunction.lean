module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FunctionExport.Thms
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FloatFunction.Thms

public section

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem constFunctionsExports_member {m : Wasm.Module} (h : ConstFunctionsExports m) :
    TypeImportsMemoriesGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, he, rfl, fun f hmem => ?_⟩
  rcases hf f hmem with h | h
  · exact ⟨i32ConstFunction_funcOK h, i32ConstFunction_funcInverse h⟩
  · exact ⟨floatConstFunction_funcOK h, floatConstFunction_funcInverse h⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ConstFunction
