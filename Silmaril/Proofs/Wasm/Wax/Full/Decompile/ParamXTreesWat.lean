module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreesWat.Defs
public import Silmaril.Wasm.Binaryen.Toolkit.WatSyntaxTotal.CallGlobal.Thms

@[expose] public section

/-! # Proofs: `XTrees` modules in the canonical read-back profile `CallFunctionsExports`

* `numVal_num`, `blockTypeOK_num`: every numeric type is `NumVal`, and its block type is
  covered.
* `code_callInstr`, `codes_callInstr`, `fn_callInstr`: the code of every subset tree, and of a
  function's writes then value, is `CallInstr`.
* `xdecls`, `xtreesModL_eq`, `xtreesModL_callMember`: `xtreesModL fs` is
  `typeImportsMemoriesGlobalsFuncsExportsModule` of its declarations, functions and exports, and
  meets every profile condition.
* `xtreesModL_canonicalReadback`: through `callFunctionsExports_canonicalReadback`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat

open Silmaril Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Wasm.Binaryen.Toolkit.Wat.Total

theorem numVal_num (t : Wasm.NumType) : NumVal (.num t) := by
  rcases t with (_ | _) | (_ | _)
  · exact .i32
  · exact .i64
  · exact .f32
  · exact .f64

theorem blockTypeOK_num (t : Wasm.NumType) : BlockTypeOK (.value (.num t)) :=
  .inr ⟨_, numVal_num t, rfl⟩

mutual
theorem code_callInstr : ∀ a : XTree, a.InCall = true → ∀ i ∈ a.code, CallInstr i
  | .local _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .leaf (.localGet _)
  | .int _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi; exact .leaf (.num (.intConst _ _))
  | .flt _ _, _, i, hi => by
    simp only [XTree.code, List.mem_singleton] at hi; subst hi
    exact .leaf (.num (.floatConst _ _))
  | .tee _ a, h, i, hi => by
    simp only [XTree.InCall] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact code_callInstr a h i hi
    · exact .leaf (.localTee _)
  | .bin _ _ a b, h, i, hi => by
    simp only [XTree.InCall, Bool.and_eq_true] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact code_callInstr a h.1 i hi
    · exact code_callInstr b h.2 i hi
    · exact .leaf (.num (.intBinOp _ _))
  | .fbin _ _ a b, h, i, hi => by
    simp only [XTree.InCall, Bool.and_eq_true] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact code_callInstr a h.1 i hi
    · exact code_callInstr b h.2 i hi
    · exact .leaf (.num (.floatBinOp _ _))
  | .icmp _ _ a b, h, i, hi => by
    simp only [XTree.InCall, Bool.and_eq_true] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact code_callInstr a h.1 i hi
    · exact code_callInstr b h.2 i hi
    · exact .intRelOp _ _
  | .block t e, h, i, hi => by
    simp only [XTree.InCall] at h
    simp only [XTree.code, List.mem_singleton] at hi
    subst hi
    exact .block (blockTypeOK_num t) (code_callInstr e h)
  | .ite t c a b, h, i, hi => by
    simp only [XTree.InCall, Bool.and_eq_true] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact code_callInstr c h.1.1 i hi
    · exact .if_ (blockTypeOK_num t) (code_callInstr a h.1.2) (code_callInstr b h.2)
  | .call _ args, h, i, hi => by
    simp only [XTree.InCall] at h
    simp only [XTree.code, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact codes_callInstr args h i hi
    · exact .call _
  | .fcmp _ _ _ _, h, _, _ => by simp [XTree.InCall] at h
  | .eqz _ _, h, _, _ => by simp [XTree.InCall] at h
  | .funop _ _ _, h, _, _ => by simp [XTree.InCall] at h
  | .sel _ _ _, h, _, _ => by simp [XTree.InCall] at h
  | .iun _ _ _, h, _, _ => by simp [XTree.InCall] at h
  | .cvt _ _, h, _, _ => by simp [XTree.InCall] at h

theorem codes_callInstr : ∀ as : List XTree, XTree.InCalls as = true →
    ∀ i ∈ XTree.codes as, CallInstr i
  | [], _, i, hi => by simp [XTree.codes] at hi
  | a :: as, h, i, hi => by
    simp only [XTree.InCalls, Bool.and_eq_true] at h
    simp only [XTree.codes, List.mem_append] at hi
    rcases hi with hi | hi
    · exact code_callInstr a h.1 i hi
    · exact codes_callInstr as h.2 i hi
end

/-- A function's whole body code (writes, then the value) is `CallInstr`. -/
theorem fn_callInstr (f : XFnL) (h : f.InCall = true) : ∀ i ∈ f.toB.code, CallInstr i := by
  simp only [XFnL.InCall, Bool.and_eq_true, List.all_eq_true] at h
  intro i hi
  simp only [XFnL.toB, List.mem_append, List.mem_flatMap] at hi
  rcases hi with ⟨w, hw, hi⟩ | hi
  · simp only [xsetCode, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact code_callInstr w.2 (h.1 w hw) i hi
    · exact .leaf (.localSet _)
  · exact code_callInstr f.body h.2 i hi

/-- The declared types `bfnMod` writes, as numeric declarations. -/
def xdecls (fs : List (String × XFnL)) : List NumericDecl :=
  fs.map fun p => (p.2.sig.1.map (.num ·), [.num p.2.sig.2])

theorem xtreesModL_eq (fs : List (String × XFnL)) :
    xtreesModL fs = typeImportsMemoriesGlobalsFuncsExportsModule (xdecls fs) [] [] []
      (xtreesModL fs).funcs (xtreesModL fs).exports := by
  simp only [xtreesModL, bfnMod, typeImportsMemoriesGlobalsFuncsExportsModule,
    typeImportsMemoriesGlobalsFuncsModule, typeImportsMemoriesGlobalsModule,
    typeImportsGlobalsModule, typeImportsModule, numericTypesModule, xdecls, List.map_map]
  rfl

theorem idx_toNat {i : Nat} (h : i < 2 ^ 32) : (Convert.idx i).val = i :=
  Nat.mod_eq_of_lt h

/-- **Membership**: under the subset, names, count and local bounds, `xtreesModL fs` is in the
canonical read-back profile `CallFunctionsExports`. -/
theorem xtreesModL_callMember (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InCall = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) : CallFunctionsExports (xtreesModL fs) := by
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
    refine ⟨?_, ?_, fn_callInstr p.2 (hsub p hp), ?_⟩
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

/-- **The canonical read-back** of the `CallInstr` slice of `XTrees`. -/
theorem xtreesModL_canonicalReadback (fs : List (String × XFnL)) (hlen : fs.length ≤ 2 ^ 32)
    (hsub : ∀ p ∈ fs, p.2.InCall = true) (hnames : ∀ p ∈ fs, NameOK p.1)
    (hb : xlocalsBoundedL fs) :
    canonicalReadback? (xtreesModL fs) = some (xtreesModL fs) :=
  callFunctionsExports_canonicalReadback (xtreesModL_callMember fs hlen hsub hnames hb)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreesWat
