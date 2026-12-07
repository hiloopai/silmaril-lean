module

public import Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Readback
public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatOps.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWat
import all Init.Data.String.Defs
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: canonical prefix inverses for the instruction families `XTrees` adds

* Prefix inverses: `floatRelOp_prefix`, `eqz_prefix`, `floatUnOp_prefix`, `convert_prefix` and
  `intUnOp_prefix`. Each goes through the shared `nullary_prefix`, with production's
  `NullaryDecode.decode_of_nullaryName`.
* The profile: `xwat_bounded`, `xwat_ok`, `xwatFunction_funcInverse`, `xwatFunction_funcOK`,
  `xwatFunctionsExports_member`, `xwatFunctionsExports_canonicalReadback`. These follow
  `CallGlobal.Readback`'s composition.
* `XTrees`: `mem_one`, `mem_two`, `code_xwat`, `codes_xwat`, `fn_xwat`,
  `xtreesModL_xwatMember`, `xtreesModL_xwat_canonicalReadback`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatOps

open Silmaril Silmaril.Wasm Silmaril.Wasm.Binaryen.Toolkit
open Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Proofs.Wasm.Binaryen.Toolkit.WatSyntaxTotal
open Silmaril.Wasm.Text
open Silmaril.Formats.SExpEncoding
open Silmaril.Wasm.Wax.Full.Decompile.Param (XWatInstr XWatFunctionIn XWatFunctionsExports)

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

theorem xwat_bounded {i : Instr} (h : XWatInstr i) : BoundedPrefixInverse i := by
  induction h with
  | leaf h => exact bounded_of_prefix (Total.localStraightInstr_prefix h)
  | intRelOp t op => exact bounded_of_prefix (intRelOp_prefix t op)
  | floatRelOp t op => exact bounded_of_prefix (floatRelOp_prefix t op)
  | eqz t => exact bounded_of_prefix (eqz_prefix t)
  | floatUnOp t op => exact bounded_of_prefix (floatUnOp_prefix t op)
  | intUnOp t op h => exact bounded_of_prefix (intUnOp_prefix t op h)
  | convert op => exact bounded_of_prefix (convert_prefix op)
  | call x => exact bounded_of_prefix (call_prefix x)
  | block hbt _ ih => exact block_bounded hbt ih
  | if_ hbt _ _ ihl ihr => exact if_bounded hbt ihl ihr

theorem xwat_ok {m : Wasm.Module} {i : Instr} (h : XWatInstr i) : InstrOK m i := by
  induction h with
  | leaf h => exact .leaf (Total.localStraightInstr_prefix h).1
  | intRelOp t op => exact .leaf (intRelOp_prefix t op).1
  | floatRelOp t op => exact .leaf (floatRelOp_prefix t op).1
  | eqz t => exact .leaf (eqz_prefix t).1
  | floatUnOp t op => exact .leaf (floatUnOp_prefix t op).1
  | intUnOp t op h => exact .leaf (intUnOp_prefix t op h).1
  | convert op => exact .leaf (convert_prefix op).1
  | call x => exact .leaf (.call x)
  | block hbt _ ih => exact .block (blockOK_of hbt) ih
  | if_ hbt _ _ ihl ihr => exact .if_ (blockOK_of hbt) ihl ihr

theorem xwatFunction_funcInverse {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : XWatFunctionIn ds f) :
    FuncInverse (moduleContextAll (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es))
      f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  have hft := functionType?_exact (moduleContextAll_typedefs _)
    (exportsModule_typeDefinition_params (ims := ims) (ms := ms) (gs := gs) (fs := fs)
      (es := es) hx)
  obtain ⟨parts, hbody, hparse⟩ := Total.bbody_parse (fun i hi => xwat_bounded (hb i hi))
  exact bodyFunction_inverse hbody hparse hl hll
    ⟨_, hft, ((anon_moduleContextAll _).append (anon_localContext _ _)).ok⟩

theorem xwatFunction_funcOK {ds : List NumericDecl} {ims : List Import}
    {ms : List MemoryType} {gs : List Global} {fs : List Func} {es : List Export} {f : Func}
    (h : XWatFunctionIn ds f) :
    FuncOK (typeImportsMemoriesGlobalsFuncsExportsModule ds ims ms gs fs es) f := by
  obtain ⟨x, locals, body⟩ := f
  obtain ⟨hl, hll, hb, ps, rs, hx⟩ := h
  exact ⟨⟨true, [], _, exportsModule_typeDefinition_params hx⟩, hll,
    fun i hi => xwat_ok (hb i hi)⟩

theorem xwatFunctionsExports_member {m : Wasm.Module} (h : XWatFunctionsExports m) :
    ReadbackGlobalsFuncsExports m := by
  obtain ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, hg, hf, he, rfl⟩ := h
  exact ⟨ds, ims, ms, gs, fs, es, hd, hi, hm, fun g hmem => Total.numConstGlobal_readback (hg g hmem),
    he, rfl, fun f hmem => ⟨xwatFunction_funcOK (hf f hmem),
      xwatFunction_funcInverse (hf f hmem)⟩⟩

theorem xwatFunctionsExports_canonicalReadback {m : Wasm.Module} (h : XWatFunctionsExports m) :
    canonicalReadback? m = some m :=
  Total.readbackGlobalsFuncsExports_canonicalReadback (xwatFunctionsExports_member h)

/-! ## `XTrees` code in the profile -/

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat
  (blockTypeOK_num numVal_num xdecls xtreesModL_eq idx_toNat)

/-- Two operands, then one instruction of the profile. -/
theorem mem_two {a b : List Instr} {i j : Instr} (ha : ∀ k ∈ a, XWatInstr k)
    (hb : ∀ k ∈ b, XWatInstr k) (hj : XWatInstr j) (hi : i ∈ a ++ b ++ [j]) : XWatInstr i := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | hi) | rfl
  · exact ha i hi
  · exact hb i hi
  · exact hj

/-- One operand, then one instruction of the profile. -/
theorem mem_one {a : List Instr} {i j : Instr} (ha : ∀ k ∈ a, XWatInstr k) (hj : XWatInstr j)
    (hi : i ∈ a ++ [j]) : XWatInstr i := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact ha i hi
  · exact hj

mutual
theorem code_xwat : ∀ a : XTree, a.InWat = true → ∀ i ∈ a.code, XWatInstr i
  | .local _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .leaf (.localGet _)
  | .int _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .leaf (.num (.intConst _ _))
  | .flt _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi
    exact .leaf (.num (.floatConst _ _))
  | .tee _ a, h, i, hi => mem_one (code_xwat a h) (.leaf (.localTee _)) hi
  | .bin _ _ a b, h, i, hi => by
    simp only [XTree.InWat, Bool.and_eq_true] at h
    exact mem_two (code_xwat a h.1) (code_xwat b h.2) (.leaf (.num (.intBinOp _ _))) hi
  | .fbin _ _ a b, h, i, hi => by
    simp only [XTree.InWat, Bool.and_eq_true] at h
    exact mem_two (code_xwat a h.1) (code_xwat b h.2) (.leaf (.num (.floatBinOp _ _))) hi
  | .icmp _ _ a b, h, i, hi => by
    simp only [XTree.InWat, Bool.and_eq_true] at h
    exact mem_two (code_xwat a h.1) (code_xwat b h.2) (.intRelOp _ _) hi
  | .fcmp _ _ a b, h, i, hi => by
    simp only [XTree.InWat, Bool.and_eq_true] at h
    exact mem_two (code_xwat a h.1) (code_xwat b h.2) (.floatRelOp _ _) hi
  | .eqz _ a, h, i, hi => mem_one (code_xwat a h) (.eqz _) hi
  | .funop _ _ a, h, i, hi => mem_one (code_xwat a h) (.floatUnOp _ _) hi
  | .cvt _ a, h, i, hi => mem_one (code_xwat a h) (.convert _) hi
  | .iun t o a, h, i, hi => by
    simp only [XTree.InWat, Bool.and_eq_true] at h
    exact mem_one (code_xwat a h.2) (.intUnOp t o h.1) hi
  | .block t e, h, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi
    subst hi
    exact .block (blockTypeOK_num t) (code_xwat e h)
  | .ite t c a b, h, i, hi => by
    simp only [XTree.InWat, Bool.and_eq_true] at h
    exact mem_one (code_xwat c h.1.1)
      (.if_ (blockTypeOK_num t) (code_xwat a h.1.2) (code_xwat b h.2)) hi
  | .call _ args, h, i, hi => mem_one (codes_xwat args h) (.call _) hi
  | .sel _ _ _, h, _, _ => by simp [XTree.InWat] at h

theorem codes_xwat : ∀ as : List XTree, XTree.InWats as = true →
    ∀ i ∈ XTree.codes as, XWatInstr i
  | [], _, i, hi => by simp [XTree.codes] at hi
  | a :: as, h, i, hi => by
    simp only [XTree.InWats, Bool.and_eq_true] at h
    simp only [XTree.codes, List.mem_append] at hi
    rcases hi with hi | hi
    · exact code_xwat a h.1 i hi
    · exact codes_xwat as h.2 i hi
end

theorem fn_xwat (f : XFnL) (h : f.InWat = true) : ∀ i ∈ f.toB.code, XWatInstr i := by
  simp only [XFnL.InWat, Bool.and_eq_true, List.all_eq_true] at h
  intro i hi
  simp only [XFnL.toB, List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨w, hw, hi⟩ | hi
  · exact mem_one (code_xwat w.2 (h.1 w hw)) (.leaf (.localSet _)) hi
  · exact code_xwat f.body h.2 i hi

theorem xtreesModL_xwatMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InWat = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : XWatFunctionsExports (xtreesModL fs) := by
  refine ⟨xdecls fs, [], [], [], (xtreesModL fs).funcs, (xtreesModL fs).exports, ?_, by simp,
    by simp, by simp, ?_, ?_, xtreesModL_eq fs⟩
  · intro d hd
    simp only [xdecls, List.mem_map] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    have := hb p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨u, -, rfl⟩ := ht
      exact numVal_num u
    · intro t ht
      simp only [List.mem_singleton] at ht
      subst ht
      exact numVal_num _
    · simp only [List.length_map]; omega
    · simp
  · intro f hf
    simp only [xtreesModL, bfnMod, List.mem_map] at hf
    obtain ⟨⟨q, i⟩, hq, rfl⟩ := hf
    have hqm := List.fst_mem_of_mem_zipIdx hq
    simp only [List.mem_map] at hqm
    obtain ⟨p, hp, rfl⟩ := hqm
    have hi : i < fs.length := by
      have := List.mem_zipIdx' hq
      simpa using this.1
    have := hb p hp
    refine ⟨?_, ?_, fn_xwat p.2 (hsub p hp), ?_⟩
    · intro t ht
      change t ∈ List.map ValType.num p.2.toB.locals at ht
      simp only [List.mem_map] at ht
      obtain ⟨u, -, rfl⟩ := ht
      exact numVal_num u
    · change (List.map ValType.num p.2.toB.locals).length < 2 ^ 32
      simp only [XFnL.toB, List.length_map]; omega
    · have hlt : i < (xdecls fs).length := by simp [xdecls]; omega
      refine ⟨((xdecls fs)[i]).1, ((xdecls fs)[i]).2, ?_⟩
      show (xdecls fs)[(Convert.idx i).val]? = _
      rw [idx_toNat (by omega), List.getElem?_eq_getElem hlt]
  · intro e he
    simp only [xtreesModL, bfnMod, List.mem_map] at he
    obtain ⟨⟨q, i⟩, hq, rfl⟩ := he
    have hqm := List.fst_mem_of_mem_zipIdx hq
    simp only [List.mem_map] at hqm
    obtain ⟨p, hp, rfl⟩ := hqm
    exact ⟨hnames p hp, trivial⟩

/-- **The canonical read-back** of every `XTrees` node kind except `select`. -/
theorem xtreesModL_xwat_canonicalReadback (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InWat = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  xwatFunctionsExports_canonicalReadback (xtreesModL_xwatMember fs hlen hsub hnames hb)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatOps
