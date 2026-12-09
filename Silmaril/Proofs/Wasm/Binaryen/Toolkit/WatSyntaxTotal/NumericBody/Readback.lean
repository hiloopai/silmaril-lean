module

public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Defs
public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Readback
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Read-back of numeric bodies

Context-independent leaves, reusing the shared read-back proofs unchanged:
* `floatRelOp_prefix`, `eqz_prefix`, `floatUnOp_prefix`, `convert_prefix` and
  `intUnOp_prefix` (when `intUnName t op` is defined) are `PrefixInverse`, through
  `nullary_prefix` with production's `NullaryDecode.decode_of_nullaryName`;
* `numericInstr_bounded` and `numericInstr_ok` go by induction through `block_bounded` and
  `if_bounded`;
* the function and module composition (`numericFunction_funcInverse`, `numericFunction_funcOK`,
  `numericFunctionsExports_member`) goes through `bbody_parse` and `bodyFunction_inverse`, as
  `CallGlobal.Readback` does.
-/

namespace Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding

theorem floatRelOp_prefix (t : FloatType) (op : FloatRelOp) :
    PrefixInverse (.floatRelOp t op) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .floatRelOp t op) rfl
  refine nullary_prefix (.nullary (.floatRelOp t op)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases_type* FloatType FloatRelOp <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.ftName, Text.Core.floatRelName]

theorem eqz_prefix (t : IntType) : PrefixInverse (.intTestOp t .eqz) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .intTestOp t .eqz) rfl
  refine nullary_prefix (.nullary (.intTestOp t)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases t <;> simp [immediateHeads, Text.Core.memOps, Text.Core.itName]

theorem floatUnOp_prefix (t : FloatType) (op : FloatUnOp) :
    PrefixInverse (.floatUnOp t op) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .floatUnOp t op) rfl
  refine nullary_prefix (.nullary (.floatUnOp t op)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases_type* FloatType FloatUnOp <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.ftName, Text.Core.floatUnName]

theorem convert_prefix (op : ConvertOp) : PrefixInverse (.convert op) := by
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName (i := .convert op) rfl
  refine nullary_prefix (.nullary (.convert op)) rfl (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases_type* ConvertOp FloatType IntType Signedness <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.convertName, Text.Core.itName,
      Text.Core.ftName, Text.Core.sxName]

theorem intUnOp_prefix (t : IntType) (op : IntUnOp) (h : (Text.Core.intUnName t op).isSome) :
    PrefixInverse (.intUnOp t op) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h
  have hn : Text.Core.nullaryName (.intUnOp t op) = some (Text.Core.itName t ++ "." ++ s) := by
    simp [Text.Core.nullaryName, hs]
  have hd := Text.Core.NullaryDecode.decode_of_nullaryName hn
  have hsyn : instructionSyntax? (.intUnOp t op) = some [K (Text.Core.itName t ++ "." ++ s)] := by
    simp [instructionSyntax?, hn]
  refine nullary_prefix (.nullary (.intUnOp t op h)) hsyn (by simp [parseNullary?, hd]) ?_ ?_ <;>
    cases t <;> cases op <;> (try rename_i sz; cases sz) <;>
    simp [Text.Core.intUnName, PackSize.width, IntType.width] at hs <;> subst hs <;>
    simp [immediateHeads, Text.Core.memOps, Text.Core.itName] <;> decide

/-! ## The profile -/

theorem numericInstr_bounded {i : Instr} (h : NumericInstr i) : BoundedPrefixInverse i := by
  induction h with
  | leaf h => exact bounded_of_prefix (localStraightInstr_prefix h)
  | intRelOp t op => exact bounded_of_prefix (intRelOp_prefix t op)
  | floatRelOp t op => exact bounded_of_prefix (floatRelOp_prefix t op)
  | eqz t => exact bounded_of_prefix (eqz_prefix t)
  | floatUnOp t op => exact bounded_of_prefix (floatUnOp_prefix t op)
  | intUnOp t op h => exact bounded_of_prefix (intUnOp_prefix t op h)
  | convert op => exact bounded_of_prefix (convert_prefix op)
  | call x => exact bounded_of_prefix (call_prefix x)
  | block hbt _ ih => exact block_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem numericInstr_ok {m : Wasm.Module} {i : Instr} (h : NumericInstr i) : InstrOK m i := by
  induction h with
  | leaf h => exact .leaf (localStraightInstr_prefix h).1
  | intRelOp t op => exact .leaf (intRelOp_prefix t op).1
  | floatRelOp t op => exact .leaf (floatRelOp_prefix t op).1
  | eqz t => exact .leaf (eqz_prefix t).1
  | floatUnOp t op => exact .leaf (floatUnOp_prefix t op).1
  | intUnOp t op h => exact .leaf (intUnOp_prefix t op h).1
  | convert op => exact .leaf (convert_prefix op).1
  | call x => exact .leaf (.call x)
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

theorem numericFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : NumericFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := bbody_parse (fun i hi => numericInstr_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem numericFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : NumericFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => numericInstr_ok (hb i hi)⟩

theorem numericFunctionsExports_member {m : Wasm.Module} (h : NumericFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨numericFunction_funcOK (hf f hmem),
      numericFunction_funcInverse (hf f hmem)⟩⟩

theorem numericFunctionsExports_canonicalReadback {m : Wasm.Module}
    (h : NumericFunctionsExports m) :
    canonicalReadback? m = some m :=
  readbackGlobalsFuncsExports_canonicalReadback (numericFunctionsExports_member h)

end Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
