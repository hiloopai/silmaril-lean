module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectParse.Thms
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Readback

@[expose] public section

/-! # Read-back of select bodies

* `select_prefix`: untyped `select` is `PrefixInverse`, through the canonical parser's `select`
  arm (`parseInstructionsFuel_select`).
* `selectInstr_bounded` and `selectInstr_ok` go by induction, using `numericInstr_bounded` and
  `numericInstr_ok` for the numeric case and `block_bounded`/`if_bounded` for nesting.
* The function and module composition (`selectFunction_funcInverse`, `selectFunction_funcOK`,
  `selectFunctionsExports_member`) is `NumericBody.Readback`'s, with `SelectInstr` bodies.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem select_prefix : PrefixInverse (.select none) :=
  ⟨.selectNone, [K "select"], by simp, rfl,
    fun fuel rest => parseInstructionsFuel_select fuel rest {}⟩

theorem selectInstr_bounded {i : Instr} (h : SelectInstr i) : BoundedPrefixInverse i := by
  induction h with
  | numeric h => exact numericInstr_bounded h
  | select => exact bounded_of_prefix select_prefix
  | block hbt _ ih => exact block_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem selectInstr_ok {m : Wasm.Module} {i : Instr} (h : SelectInstr i) : InstrOK m i := by
  induction h with
  | numeric h => exact numericInstr_ok h
  | select => exact .leaf .selectNone
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

theorem selectFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : SelectFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => selectInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem selectFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : SelectFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => selectInstr_ok (hb i hi)⟩

theorem selectFunctionsExports_member {m : Wasm.Module} (h : SelectFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨selectFunction_funcOK (hf f hmem),
      selectFunction_funcInverse (hf f hmem)⟩⟩

theorem selectFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : SelectFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (selectFunctionsExports_member h)

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
