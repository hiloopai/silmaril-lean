module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.SelectBody.Thms
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamXTreesWat

@[expose] public section

/-! # Proofs: `XTrees` modules in the `SelectBody` read-back profile

* `mem_one`, `mem_two`, `code_select`, `codes_select`, `fn_select`: the code of every
  `XTree.InSelect` tree, and of a function's writes then value, is `SelectInstr`.
* `xtreesModL_selectMember`: `xtreesModL fs` is a `SelectFunctionsExports` member. The shell
  facts (`xdecls`, `xtreesModL_eq`, `idx_toNat`) are shared with `ParamXTreesWat`.
* `xtreesModL_select_canonicalReadback`: through the public
  `selectFunctionsExports_canonicalReadback`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total
open Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat
  (blockTypeOK_num numVal_num xdecls xtreesModL_eq idx_toNat)

/-- Two operands, then one instruction of the profile. -/
theorem mem_two {a b : List Instr} {i j : Instr} (ha : ∀ k ∈ a, SelectInstr k)
    (hb : ∀ k ∈ b, SelectInstr k) (hj : SelectInstr j)
    (hi : i ∈ a ++ b ++ [j]) : SelectInstr i := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | hi) | rfl
  · exact ha i hi
  · exact hb i hi
  · exact hj

/-- One operand, then one instruction of the profile. -/
theorem mem_one {a : List Instr} {i j : Instr} (ha : ∀ k ∈ a, SelectInstr k) (hj : SelectInstr j)
    (hi : i ∈ a ++ [j]) : SelectInstr i := by
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with hi | rfl
  · exact ha i hi
  · exact hj

mutual
theorem code_select : ∀ a : XTree, a.InSelect = true → ∀ i ∈ a.code, SelectInstr i
  | .local _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .numeric (.leaf (.localGet _))
  | .int _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi
    exact .numeric (.leaf (.num (.intConst _ _)))
  | .flt _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi
    exact .numeric (.leaf (.num (.floatConst _ _)))
  | .tee _ a, h, i, hi => mem_one (code_select a h) (.numeric (.leaf (.localTee _))) hi
  | .bin _ _ a b, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    exact mem_two (code_select a h.1) (code_select b h.2)
      (.numeric (.leaf (.num (.intBinOp _ _)))) hi
  | .fbin _ _ a b, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    exact mem_two (code_select a h.1) (code_select b h.2)
      (.numeric (.leaf (.num (.floatBinOp _ _)))) hi
  | .icmp _ _ a b, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    exact mem_two (code_select a h.1) (code_select b h.2) (.numeric (.intRelOp _ _)) hi
  | .fcmp _ _ a b, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    exact mem_two (code_select a h.1) (code_select b h.2) (.numeric (.floatRelOp _ _)) hi
  | .eqz _ a, h, i, hi => mem_one (code_select a h) (.numeric (.eqz _)) hi
  | .funop _ _ a, h, i, hi => mem_one (code_select a h) (.numeric (.floatUnOp _ _)) hi
  | .cvt _ a, h, i, hi => mem_one (code_select a h) (.numeric (.convert _)) hi
  | .iun t o a, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    exact mem_one (code_select a h.2) (.numeric (.intUnOp t o h.1)) hi
  | .block t e, h, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi
    subst hi
    exact .block (blockTypeOK_num t) (code_select e h)
  | .ite t c a b, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    exact mem_one (code_select c h.1.1)
      (.if_ (blockTypeOK_num t) (code_select a h.1.2) (code_select b h.2)) hi
  | .call _ args, h, i, hi => mem_one (codes_select args h) (.numeric (.call _)) hi
  | .sel a b c, h, i, hi => by
    simp only [XTree.InSelect, Bool.and_eq_true] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | hi) | hi) | rfl
    · exact code_select a h.1.1 i hi
    · exact code_select b h.1.2 i hi
    · exact code_select c h.2 i hi
    · exact .select

theorem codes_select : ∀ as : List XTree, XTree.InSelects as = true →
    ∀ i ∈ XTree.codes as, SelectInstr i
  | [], _, i, hi => by simp [XTree.codes] at hi
  | a :: as, h, i, hi => by
    simp only [XTree.InSelects, Bool.and_eq_true] at h
    simp only [XTree.codes, List.mem_append] at hi
    rcases hi with hi | hi
    · exact code_select a h.1 i hi
    · exact codes_select as h.2 i hi
end

theorem fn_select (f : XFnL) (h : f.InSelect = true) : ∀ i ∈ f.toB.code, SelectInstr i := by
  simp only [XFnL.InSelect, Bool.and_eq_true, List.all_eq_true] at h
  intro i hi
  simp only [XFnL.toB, List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨w, hw, hi⟩ | hi
  · exact mem_one (code_select w.2 (h.1 w hw)) (.numeric (.leaf (.localSet _))) hi
  · exact code_select f.body h.2 i hi

theorem xtreesModL_selectMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InSelect = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : SelectFunctionsExports (xtreesModL fs) := by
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
    refine ⟨?_, ?_, fn_select p.2 (hsub p hp), ?_⟩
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

/-- **The canonical read-back** of every `XTrees` node kind, including `select`. -/
theorem xtreesModL_select_canonicalReadback (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InSelect = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  selectFunctionsExports_canonicalReadback (xtreesModL_selectMember fs hlen hsub hnames hb)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWatSelect
