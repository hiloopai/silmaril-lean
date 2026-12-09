module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.ReturnCallBody.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Readback

@[expose] public section

/-! # Read-back of tail-call bodies

* `returnCall_prefix`: direct `return_call x` is `PrefixInverse`, through the canonical parser's
  `return_call` arm and the index inverse, as `call_prefix` is for `call`.
* `returnCallInstr_bounded` and `returnCallInstr_ok` go by induction, using
  `selectInstr_bounded`/`selectInstr_ok` for the `select` case and `block_bounded`/`if_bounded`
  for nesting.
* The function and module composition (`returnCallFunction_funcInverse`,
  `returnCallFunction_funcOK`, `returnCallFunctionsExports_member`) is `SelectBody.Readback`'s,
  with `ReturnCallInstr` bodies.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem returnCall_prefix (x : FuncIdx) : PrefixInverse (.returnCall x) := by
  refine ⟨.returnCall x, [K "return_call", K (toString x.toNat)], by simp,
    by simp [instructionSyntax?, (index_inverse x).1], fun fuel rest => ?_⟩
  have hx : parseIndex? (K x.toNat.repr) = some x := (index_inverse x).2
  simp [parseInstructionsFuel?, hx, Option.map_eq_bind]

theorem returnCallInstr_bounded {i : Instr} (h : ReturnCallInstr i) :
    BoundedPrefixInverse i := by
  induction h with
  | select h => exact selectInstr_bounded h
  | returnCall x => exact bounded_of_prefix (returnCall_prefix x)
  | block hbt _ ih => exact block_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem returnCallInstr_ok {m : Wasm.Module} {i : Instr} (h : ReturnCallInstr i) :
    InstrOK m i := by
  induction h with
  | select h => exact selectInstr_ok h
  | returnCall x => exact .leaf (.returnCall x)
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

theorem returnCallFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : ReturnCallFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => returnCallInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem returnCallFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : ReturnCallFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => returnCallInstr_ok (hb i hi)⟩

theorem returnCallFunctionsExports_member {m : Wasm.Module} (h : ReturnCallFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨returnCallFunction_funcOK (hf f hmem),
      returnCallFunction_funcInverse (hf f hmem)⟩⟩

theorem returnCallFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : ReturnCallFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (returnCallFunctionsExports_member h)

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
