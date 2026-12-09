module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.FastBody.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Readback

@[expose] public section

/-! # Read-back of fast-path bodies

* `nop_prefix`, `unreachable_prefix` and `drop_prefix` are `PrefixInverse`, through the shared
  `nullary_prefix` with production's `NullaryDecode.decode_of_nullaryName`, as `return_prefix`
  is.
* `fastInstr_bounded` and `fastInstr_ok` go by induction, using `returnCallInstr_bounded`/`_ok`
  and `callInstr_bounded`/`_ok` for the two included profiles, and `block_bounded`,
  `loop_bounded` and `if_bounded` for nesting.
* The function and module composition (`fastFunction_funcInverse`, `fastFunction_funcOK`,
  `fastFunctionsExports_member`) is `ReturnCallBody.Readback`'s, with `FastInstr` bodies.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem nop_prefix : PrefixInverse .nop := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .nop) rfl
  refine nullary_prefix (.nullary .nop) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    simp [immediateHeads, Text.Core.memOps]

theorem unreachable_prefix : PrefixInverse .unreachable := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .unreachable) rfl
  refine nullary_prefix (.nullary .unreachable) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    simp [immediateHeads, Text.Core.memOps]

theorem drop_prefix : PrefixInverse .drop := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .drop) rfl
  refine nullary_prefix (.nullary .drop) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    simp [immediateHeads, Text.Core.memOps]

theorem fastInstr_bounded {i : Instr} (h : FastInstr i) : BoundedPrefixInverse i := by
  induction h with
  | returnCall h => exact returnCallInstr_bounded h
  | call h => exact callInstr_bounded h
  | nop => exact bounded_of_prefix nop_prefix
  | unreachable => exact bounded_of_prefix unreachable_prefix
  | drop => exact bounded_of_prefix drop_prefix
  | block hbt _ ih => exact block_bounded hbt ih
  | loop hbt _ ih => exact loop_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem fastInstr_ok {m : Wasm.Module} {i : Instr} (h : FastInstr i) : InstrOK m i := by
  induction h with
  | returnCall h => exact returnCallInstr_ok h
  | call h => exact callInstr_ok h
  | nop => exact .leaf (.nullary .nop)
  | unreachable => exact .leaf (.nullary .unreachable)
  | drop => exact .leaf (.nullary .drop)
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | loop hbt _ ih => exact .loop (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

theorem fastFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : FastFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => fastInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem fastFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : FastFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => fastInstr_ok (hb i hi)⟩

theorem fastFunctionsExports_member {m : Wasm.Module} (h : FastFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨fastFunction_funcOK (hf f hmem),
      fastFunction_funcInverse (hf f hmem)⟩⟩

theorem fastFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : FastFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (fastFunctionsExports_member h)

/-! ## Inclusions -/

theorem fastFunctionsExports_of_returnCall {m : Wasm.Module} (h : ReturnCallFunctionsExports m) :
    FastFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun f hmem => ?_, he, rfl⟩
  obtain ⟨hl, hll, hb, hx⟩ := hf f hmem
  exact ⟨hl, hll, fun i hi => .returnCall (hb i hi), hx⟩

theorem fastFunctionsExports_of_call {m : Wasm.Module} (h : CallFunctionsExports m) :
    FastFunctionsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  refine ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, fun f hmem => ?_, he, rfl⟩
  obtain ⟨hl, hll, hb, hx⟩ := hf f hmem
  exact ⟨hl, hll, fun i hi => .call (hb i hi), hx⟩

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
