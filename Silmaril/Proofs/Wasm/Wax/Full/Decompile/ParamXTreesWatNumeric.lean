module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.NumericBody.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWat

@[expose] public section

/-! # Proofs: `XTrees` modules in the `NumericBody` read-back profile

* `mem_one`, `mem_two`, `code_numeric`, `codes_numeric`, `fn_numeric`: the code of every
  `XTree.InNumeric` tree, and of a function's writes then value, is `NumericInstr`.
* `xtreesModL_numericMember`: `xtreesModL fs` is a `NumericFunctionsExports` member. The shell
  facts (`xdecls`, `xtreesModL_eq`, `idx_toNat`) are shared with `ParamXTreesWat`.
* `xtreesModL_numeric_canonicalReadback`: through the public
  `numericFunctionsExports_canonicalReadback`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat
  (blockTypeOK_num numVal_num xdecls xtreesModL_eq idx_toNat)

/-- Two operands, then one instruction of the profile. -/
theorem mem_two {a b : List Instr} {i j : Instr} (ha : ∀ k ∈ a, NumericInstr k)
    (hb : ∀ k ∈ b, NumericInstr k) (hj : NumericInstr j)
    (hi : i ∈ a ++ b ++ [j]) : NumericInstr i := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | hi) | rfl
  · exact ha i hi
  · exact hb i hi
  · exact hj

/-- One operand, then one instruction of the profile. -/
theorem mem_one {a : List Instr} {i j : Instr} (ha : ∀ k ∈ a, NumericInstr k) (hj : NumericInstr j)
    (hi : i ∈ a ++ [j]) : NumericInstr i := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact ha i hi
  · exact hj

mutual
theorem code_numeric : ∀ a : XTree, a.InNumeric = true → ∀ i ∈ a.code, NumericInstr i
  | .local _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .leaf (.localGet _)
  | .int _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .leaf (.num (.intConst _ _))
  | .flt _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi
    exact .leaf (.num (.floatConst _ _))
  | .tee _ a, h, i, hi => mem_one (code_numeric a h) (.leaf (.localTee _)) hi
  | .bin _ _ a b, h, i, hi => by
    simp only [XTree.InNumeric, Bool.and_eq_true] at h
    exact mem_two (code_numeric a h.1) (code_numeric b h.2) (.leaf (.num (.intBinOp _ _))) hi
  | .fbin _ _ a b, h, i, hi => by
    simp only [XTree.InNumeric, Bool.and_eq_true] at h
    exact mem_two (code_numeric a h.1) (code_numeric b h.2) (.leaf (.num (.floatBinOp _ _))) hi
  | .icmp _ _ a b, h, i, hi => by
    simp only [XTree.InNumeric, Bool.and_eq_true] at h
    exact mem_two (code_numeric a h.1) (code_numeric b h.2) (.intRelOp _ _) hi
  | .fcmp _ _ a b, h, i, hi => by
    simp only [XTree.InNumeric, Bool.and_eq_true] at h
    exact mem_two (code_numeric a h.1) (code_numeric b h.2) (.floatRelOp _ _) hi
  | .eqz _ a, h, i, hi => mem_one (code_numeric a h) (.eqz _) hi
  | .funop _ _ a, h, i, hi => mem_one (code_numeric a h) (.floatUnOp _ _) hi
  | .cvt _ a, h, i, hi => mem_one (code_numeric a h) (.convert _) hi
  | .iun t o a, h, i, hi => by
    simp only [XTree.InNumeric, Bool.and_eq_true] at h
    exact mem_one (code_numeric a h.2) (.intUnOp t o h.1) hi
  | .block t e, h, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi
    subst hi
    exact .block (blockTypeOK_num t) (code_numeric e h)
  | .ite t c a b, h, i, hi => by
    simp only [XTree.InNumeric, Bool.and_eq_true] at h
    exact mem_one (code_numeric c h.1.1)
      (.if_ (blockTypeOK_num t) (code_numeric a h.1.2) (code_numeric b h.2)) hi
  | .call _ args, h, i, hi => mem_one (codes_numeric args h) (.call _) hi
  | .sel _ _ _, h, _, _ => by simp [XTree.InNumeric] at h

theorem codes_numeric : ∀ as : List XTree, XTree.InNumerics as = true →
    ∀ i ∈ XTree.codes as, NumericInstr i
  | [], _, i, hi => by simp [XTree.codes] at hi
  | a :: as, h, i, hi => by
    simp only [XTree.InNumerics, Bool.and_eq_true] at h
    simp only [XTree.codes, List.mem_append] at hi
    rcases hi with hi | hi
    · exact code_numeric a h.1 i hi
    · exact codes_numeric as h.2 i hi
end

theorem fn_numeric (f : XFnL) (h : f.InNumeric = true) : ∀ i ∈ f.toB.code, NumericInstr i := by
  simp only [XFnL.InNumeric, Bool.and_eq_true, List.all_eq_true] at h
  intro i hi
  simp only [XFnL.toB, List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨w, hw, hi⟩ | hi
  · exact mem_one (code_numeric w.2 (h.1 w hw)) (.leaf (.localSet _)) hi
  · exact code_numeric f.body h.2 i hi

theorem xtreesModL_numericMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InNumeric = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : NumericFunctionsExports (xtreesModL fs) := by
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
    refine ⟨?_, ?_, fn_numeric p.2 (hsub p hp), ?_⟩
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
theorem xtreesModL_numeric_canonicalReadback (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InNumeric = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  numericFunctionsExports_canonicalReadback (xtreesModL_numericMember fs hlen hsub hnames hb)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatNumeric
