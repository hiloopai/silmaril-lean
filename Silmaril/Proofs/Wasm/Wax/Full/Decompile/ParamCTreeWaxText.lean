module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.CTreeWaxText.Defs
public import Silmaril.Wasm.Wax.Full.Compile.Wat.Module.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxWat
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamOpTreeWaxText
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.Literal

@[expose] public section

/-! # Proofs: the exact rendering of every lowered constant tree

* `expandChecked_ctree`, `declareRefs_ctree`, `aliases_ctree`, `noIf_ctree`: the stages
  `Wat.renderModule .plain` runs before layout leave `ctreeLowered t c` unchanged, as for
  operator trees. A constant is a plain `.const` instruction, and the per-instruction steps are
  closed by `rfl`. The append lemmas are `OpTreeWaxWat`'s.
* `const_line`: a constant is the single line of its `plain` text. `Wat.items` splits
  `t.const s` into `t.const` and `s`, since the signed spelling has no space, quote or
  parenthesis (`spelling_shape`, from `spelling_chars`: digits after an optional `-`).
  `Wat.fill` puts both back on one line, since the spelling has at most 21 characters: the
  magnitude is below `2^64 < 10^20`.
* `body_lines`, `renderModule_ctree_eq`: one line per body instruction, and the whole text.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open OpTreeWaxWat

theorem preorder_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    Target.preorderList c.tcode = c.tcode
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [CTree.tcode, preorder_append, preorder_ctcode a, preorder_ctcode b]
    rfl

theorem mem_ctcode {t : Silmaril.Wasm.IntType} : ∀ (c : CTree t), ∀ i ∈ c.tcode,
    (∃ x, i = .localGet x) ∨ (∃ op, i = .binOp op) ∨ (∃ k, i = .const k)
  | .param k, i, h => by simp [CTree.tcode] at h; exact Or.inl ⟨_, h⟩
  | .lit b, i, h => by simp [CTree.tcode] at h; exact Or.inr (Or.inr ⟨_, h⟩)
  | .bin o a b, i, h => by
    simp only [CTree.tcode, List.mem_append, List.mem_singleton] at h
    rcases h with (h | h) | h
    · exact mem_ctcode a i h
    · exact mem_ctcode b i h
    · exact Or.inr (Or.inl ⟨_, h⟩)

theorem refFuncs_ctcode {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, Resolve.refFuncs c.tcode = []
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    have ha := refFuncs_ctcode a
    have hb := refFuncs_ctcode b
    simp only [Resolve.refFuncs, preorder_ctcode] at ha hb ⊢
    simp [CTree.tcode, List.filterMap_append, ha, hb]

theorem sugar_ctcode {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, SugarExpand.instrs c.tcode = c.tcode
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [CTree.tcode, sugar_instrs_append, sugar_ctcode a, sugar_ctcode b]
    rfl

theorem check_ctcode {t : Silmaril.Wasm.IntType} : ∀ c : CTree t,
    SugarExpand.checkInstrs c.tcode = .ok ()
  | .param k => rfl
  | .lit b => rfl
  | .bin o a b => by
    simp only [CTree.tcode, check_append, check_ctcode a, check_ctcode b]
    rfl

theorem aliases_instrs_ctcode {t : Silmaril.Wasm.IntType} (ds : Aliases.Defs) :
    ∀ c : CTree t, Aliases.instrs ds c.tcode = .ok c.tcode
  | .param k => by simp [CTree.tcode, Aliases.instrs, Aliases.instr]; rfl
  | .lit b => by simp [CTree.tcode, Aliases.instrs, Aliases.instr]; rfl
  | .bin o a b => by
    simp only [CTree.tcode, aliases_instrs_append, aliases_instrs_ctcode ds a,
      aliases_instrs_ctcode ds b]
    simp [Aliases.instrs, Aliases.instr]; rfl

theorem expandChecked_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    SugarExpand.expandChecked (ctreeLowered t c) = .ok (ctreeLowered t c) := by
  simp only [SugarExpand.expandChecked, SugarExpand.check, ctreeLowered,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, check_ctcode]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons, List.map_nil,
    SugarExpand.field, sugar_ctcode]

theorem declareRefs_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Resolve.declareRefs (ctreeLowered t c) = ctreeLowered t c := by
  simp [Resolve.declareRefs, ctreeLowered, Resolve.fieldImports, refFuncs_ctcode]

theorem aliases_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Aliases.expand (ctreeLowered t c) = .ok (ctreeLowered t c) := by
  cases t <;>
    simp [Aliases.expand, ctreeLowered, Aliases.field, Aliases.typeUse, Aliases.subType,
      Aliases.funcType, Aliases.valType, Aliases.valTypeFuel, aliases_instrs_ctcode, tval, bind,
      Except.bind, pure, Except.pure, Functor.map, Except.map]

theorem noIf_ctree (t : Silmaril.Wasm.IntType) (c : CTree t) :
    (ctreeLowered t c).fields.any Wat.hasIfAnnotation = false := by
  simp only [ctreeLowered, List.any_cons, List.any_nil, Wat.hasIfAnnotation, preorder_ctcode,
    Bool.or_false, Bool.false_or]
  rw [List.any_eq_false]
  intro i hi
  rcases mem_ctcode c i hi with ⟨x, rfl⟩ | ⟨op, rfl⟩ | ⟨k, rfl⟩ <;> simp

/-- A character that `Wat.items` copies without splitting or tracking. -/
abbrev PlainChar (c : Char) : Prop := c ≠ ' ' ∧ c ≠ '"' ∧ c ≠ '(' ∧ c ≠ ')'

theorem go_plain (d : Nat) : ∀ (cs r cur : List Char), (∀ c ∈ cs, PlainChar c) →
    Wat.items.go (cs ++ r) d false false cur = Wat.items.go r d false false (cs.reverse ++ cur)
  | [], r, cur, _ => rfl
  | c :: cs, r, cur, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h c List.mem_cons_self
    have e : Wat.items.go ((c :: cs) ++ r) d false false cur =
        Wat.items.go (cs ++ r) d false false (c :: cur) := by
      simp [Wat.items.go, h1, h2, h3, h4]
    rw [e, go_plain d cs r (c :: cur) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem digit_plain {c : Char} (h : c.isDigit = true) : PlainChar c := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : 48 ≤ c.toNat := by
    have := UInt32.le_iff_toNat_le.mp h.1; simp only [Char.toNat]; simpa using this
  have h2 : c.toNat ≤ 57 := by
    have := UInt32.le_iff_toNat_le.mp h.2; simp only [Char.toNat]; simpa using this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro hc <;> subst hc <;> simp at h1 h2

theorem toDigits10_length : ∀ {n D : Nat}, 1 ≤ D → n < 10 ^ D → (Nat.toDigits 10 n).length ≤ D
  | n, D, hD, hn => by
    rw [Nat.toDigits_eq_ite (by decide)]
    split
    · simpa using hD
    · rename_i h
      obtain ⟨D', rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      have hD' : 1 ≤ D' := by
        rcases Nat.eq_zero_or_pos D' with h0 | h0
        · subst h0; simp at hn; omega
        · exact h0
      have : n / 10 < 10 ^ D' := by rw [Nat.pow_succ] at hn; omega
      have ih := toDigits10_length hD' this
      simp; omega
  decreasing_by omega

/-- The signed decimal spelling is digits after an optional `-`. -/
theorem spelling_chars {N : Nat} (b : BitVec N) :
    ∀ c ∈ (Decompile.Literal.intSpelling b).toList, c.isDigit = true ∨ c = '-' := by
  have hd : ∀ m : Nat, ∀ c ∈ (toString m).toList, c.isDigit = true := by
    intro m c hc
    simp only [toString, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  unfold Decompile.Literal.intSpelling
  split
  · intro c hc
    simp only [String.toList_append, List.mem_append] at hc
    rcases hc with hc | hc
    · simp at hc; exact Or.inr hc
    · exact Or.inl (hd _ c hc)
  · intro c hc; exact Or.inl (hd _ c hc)

/-- The signed decimal spelling is not empty. -/
theorem spelling_ne {N : Nat} (b : BitVec N) : (Decompile.Literal.intSpelling b).toList ≠ [] := by
  unfold Decompile.Literal.intSpelling
  split
  · simp
  · simp [toString, Nat.toList_repr, Nat.toDigits_ne_nil]

theorem repr_length {m : Nat} (h : m < 10 ^ 20) : (toString m).toList.length ≤ 20 := by
  simp only [toString, Nat.toList_repr]
  exact toDigits10_length (by decide) h

theorem spelling_shape {N : Nat} (hN : 0 < N) (hN64 : N ≤ 64) (b : BitVec N) :
    ∃ cs, (Decompile.Literal.intSpelling b).toList = cs ∧ cs ≠ [] ∧ (∀ c ∈ cs, PlainChar c) ∧
      cs.length ≤ 21 := by
  refine ⟨_, rfl, spelling_ne b, fun c hc => ?_, ?_⟩
  · rcases spelling_chars b c hc with h | rfl
    · exact digit_plain h
    · exact ⟨by decide, by decide, by decide, by decide⟩
  have hlt := Proofs.Wasm.Wax.Full.Decompile.Literal.natAbs_toInt_lt hN b
  have h64 : 2 ^ N ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hN64
  have h20 : (2 : Nat) ^ 64 < 10 ^ 20 := by decide
  unfold Decompile.Literal.intSpelling
  split
  · have hm : (-b.toInt).toNat < 10 ^ 20 := by omega
    have := repr_length hm
    rw [String.toList_append, List.length_append]
    have h1 : "-".toList.length = 1 := rfl
    omega
  · have hm : b.toInt.toNat < 10 ^ 20 := by omega
    have := repr_length hm
    omega

theorem go_nil (d : Nat) (cur : List Char) (h : cur ≠ []) :
    Wat.items.go [] d false false cur = [String.ofList cur.reverse] := by
  simp [Wat.items.go, h]

theorem items_kw (kw s : String) (hkw : ∀ c ∈ kw.toList, PlainChar c) (hkne : kw.toList ≠ [])
    (hs : ∀ c ∈ s.toList, PlainChar c) (hsne : s.toList ≠ []) :
    Wat.items (kw ++ " " ++ s) = [kw, s] := by
  have e : (kw ++ " " ++ s).toList = kw.toList ++ (' ' :: (s.toList ++ [])) := by
    simp [String.toList_append]
  unfold Wat.items
  rw [e, go_plain 0 kw.toList _ [] hkw]
  have hk : kw ≠ "" := by intro h; subst h; exact hkne rfl
  have step : Wat.items.go (' ' :: (s.toList ++ [])) 0 false false (kw.toList.reverse ++ []) =
      [String.ofList (kw.toList.reverse ++ []).reverse] ++
        Wat.items.go (s.toList ++ []) 0 false false [] := by
    simp [Wat.items.go, hk]
  rw [step, go_plain 0 s.toList [] [] hs, go_nil 0 _ (by simpa using hsne)]
  simp

theorem fill_two (a s : String) (ha : a ≠ "") (h : 2 + a.length + 1 + s.length ≤ Wat.margin) :
    Wat.fill 2 [a, s] = [a ++ " " ++ s] := by
  have ha' : a.isEmpty = false := by simpa [String.isEmpty_iff] using ha
  have h1 : 2 + a.length ≤ Wat.margin := by omega
  have h2 : (a ++ " " ++ s).isEmpty = false := by
    simp [ha]
  simp [Wat.fill, Wat.fill.go, ha', h1, h, h2]

theorem const_kw_line (kw s : String) (hkw : ∀ c ∈ kw.toList, PlainChar c) (hkne : kw ≠ "")
    (hklen : kw.length = 9) (hs : ∀ c ∈ s.toList, PlainChar c) (hsne : s.toList ≠ [])
    (hslen : s.toList.length ≤ 21) :
    Wat.fillLines 1 (Wat.items (kw ++ " " ++ s)) = [⟨1, kw ++ " " ++ s⟩] := by
  rw [items_kw kw s hkw (by simpa using hkne) hs hsne]
  unfold Wat.fillLines
  rw [fill_two kw s hkne (by rw [hklen, ← String.length_toList]; simp [Wat.margin]; omega)]
  rfl

theorem const_line (t : Silmaril.Wasm.IntType) (b : BitVec t.width) :
    Wat.instrLines 1 (.const (tconst t b)) = .ok [bodyLine (.const (tconst t b))] := by
  obtain ⟨cs, hcs, hne, hpl, hlen⟩ :=
    spelling_shape (by cases t <;> decide) (by cases t <;> decide) b
  have hs : ∀ c ∈ (Decompile.Literal.intSpelling b).toList, PlainChar c := hcs ▸ hpl
  have hsne : (Decompile.Literal.intSpelling b).toList ≠ [] := hcs ▸ hne
  have hsl : (Decompile.Literal.intSpelling b).toList.length ≤ 21 := hcs ▸ hlen
  cases t
  · have := const_kw_line "i32.const" _ (by decide) (by decide) rfl hs hsne hsl
    simp only [tconst, Wat.instrLines, Wat.plain, bodyLine, Wat.const, bind, Except.bind, pure,
      Except.pure, Except.toOption, Option.getD]
    rw [show "i32.const " ++ Decompile.Literal.intSpelling b =
      "i32.const" ++ " " ++ Decompile.Literal.intSpelling b from rfl, this]
  · have := const_kw_line "i64.const" _ (by decide) (by decide) rfl hs hsne hsl
    simp only [tconst, Wat.instrLines, Wat.plain, bodyLine, Wat.const, bind, Except.bind, pure,
      Except.pure, Except.toOption, Option.getD]
    rw [show "i64.const " ++ Decompile.Literal.intSpelling b =
      "i64.const" ++ " " ++ Decompile.Literal.intSpelling b from rfl, this]

theorem body_lines {t : Silmaril.Wasm.IntType} :
    ∀ c : CTree t, Wat.instrsLines 1 c.tcode = .ok (c.tcode.map bodyLine)
  | .param k => by
    simp only [CTree.tcode, Wat.instrsLines]
    rw [OpTreeWaxText.leaf_line k]
    rfl
  | .lit b => by
    simp only [CTree.tcode, Wat.instrsLines]
    rw [const_line t b]
    rfl
  | .bin o a b => by
    simp only [CTree.tcode, OpTreeWaxText.lines_append, body_lines a, body_lines b]
    simp only [Wat.instrsLines, OpTreeWaxText.op_line t o]
    simp [bind, Except.bind, pure, Except.pure, List.map_append]

theorem renderModule_ctree_eq (t : Silmaril.Wasm.IntType) (c : CTree t) :
    Wat.renderModule .plain (ctreeLowered t c) = .ok (ctreeWaxText t c) := by
  have hne : c.tcode.isEmpty = false := by
    cases c <;> simp [CTree.tcode]
  unfold Wat.renderModule
  simp only [noIf_ctree, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    expandChecked_ctree, declareRefs_ctree, aliases_ctree,
    bind, Except.bind, pure, Except.pure]
  simp [ctreeLowered, Wat.fieldLines, hne, body_lines, bind, Except.bind, pure, Except.pure,
    List.mapM_cons, List.mapM_nil, Except.map, ctreeWaxText, ctreeWaxLines, waxHeader, treeTypes,
    treeTypeUse]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.CTreeWaxText
