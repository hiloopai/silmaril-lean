module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.CompileWatSeam.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleParse.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Pipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32Classifier.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.F32ClassifierFinite.Thms
public import Silmaril.Wasm.Wax.Full.Pipeline.Defs
import Mathlib.Tactic.IntervalCases
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: Wax's native `.plain` text of the lowered `f32` constant module, and `compileWat` -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Wat

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param Silmaril.Wasm.Wax.Full.Target
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile.Param.F32Wat Silmaril.Wasm.Wax.Full.Decompile.Param.F32ModuleLower
open Silmaril.Formats.SExpEncoding.Wat

/-! ## The text `f32Text b`: identifier characters, at most 16 of them -/

def Good (L : List Char) : Prop := ∀ c ∈ L, IsIdChar c

theorem good_append {a b : List Char} (ha : Good a) (hb : Good b) : Good (a ++ b) := by
  intro c hc; rcases List.mem_append.mp hc with h | h; exact ha c h; exact hb c h

theorem good_lit (s : String) (h : decide (∀ c ∈ s.toList, IsIdChar c) = true) : Good s.toList := by
  unfold Good; exact of_decide_eq_true h

theorem digitChar_id {d : Nat} (h : d < 16) : IsIdChar d.digitChar := by
  interval_cases d <;> decide

theorem good_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) : Good (Nat.toDigits b n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.toDigits_eq_ite hb]
    by_cases h : n < b
    · simp only [h, ↓reduceIte]; intro c hc; simp at hc; subst hc; exact digitChar_id (by omega)
    · simp only [h, ↓reduceIte]
      exact good_append (ih _ (Nat.div_lt_self (by omega) hb))
        (by intro c hc; simp at hc; subst hc; exact digitChar_id (by have := Nat.mod_lt n (show 0 < b by omega); omega))

theorem len_toDigits_le {b : Nat} (hb : 1 < b) (n k : Nat) (hk : 1 ≤ k) (hn : n < b ^ k) :
    (Nat.toDigits b n).length ≤ k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [Nat.toDigits_eq_ite hb]
    by_cases h : n < b
    · simp [h]
    · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
      have hk1 : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · simp at hn; omega
        · exact hpos
      have : n / b < b ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [pow_succ] at hn; exact hn
      have := ih (n / b) hk1 this
      omega

theorem hex6 (n : Nat) (hn : n < 16 ^ 6) :
    Good (Decompile.Convert.hexDigits 6 n).toList ∧ (Decompile.Convert.hexDigits 6 n).toList.length = 6 := by
  have hl := len_toDigits_le (by decide : 1 < 16) n 6 (by decide) hn
  simp only [Decompile.Convert.hexDigits, String.toList_append, String.toList_ofList]
  refine ⟨good_append (by intro c hc; rw [List.eq_of_mem_replicate hc]; decide) (good_toDigits (by decide) (by decide) n), ?_⟩
  simp; omega

theorem repr_small (k : Int) (h1 : -126 ≤ k) (h2 : k ≤ 127) :
    Good k.repr.toList ∧ k.repr.toList.length ≤ 4 := by
  rw [Int.repr_eq_ite]
  split
  · rw [Nat.toList_repr]
    have := len_toDigits_le (by decide : 1 < 10) k.toNat 3 (by decide) (by omega)
    exact ⟨good_toDigits (by decide) (by decide) _, by omega⟩
  · rw [String.toList_append, Nat.toList_repr]
    have := len_toDigits_le (by decide : 1 < 10) (-k).toNat 3 (by decide) (by omega)
    refine ⟨good_append (good_lit "-" (by decide)) (good_toDigits (by decide) (by decide) _), ?_⟩
    simp; omega

theorem repr_nonneg_len (k : Int) (h1 : 0 ≤ k) (h2 : k ≤ 127) : k.repr.toList.length ≤ 3 := by
  rw [Int.repr_eq_ite]; simp only [h1, ↓reduceIte, Nat.toList_repr]
  exact len_toDigits_le (by decide : 1 < 10) k.toNat 3 (by decide) (by omega)

theorem mag_ok (b : BitVec 32) :
    Good (floatMag 8 23 b.toNat).toList ∧ (floatMag 8 23 b.toNat).toList.length ≤ 15 := by
  have hlt : b.toNat / 2 ^ 23 % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by decide)
  have hM : b.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  by_cases h255 : b.toNat / 2 ^ 23 % 2 ^ 8 = 255
  · by_cases hm : b.toNat % 2 ^ 23 = 0
    · rw [F32Classifier.floatMag_f32_inf b h255 hm]; exact ⟨good_lit _ (by decide), by decide⟩
    · rw [F32Classifier.floatMag_f32_nan b h255 hm]
      have hl := len_toDigits_le (by decide : 1 < 16) (b.toNat % 2 ^ 23) 6 (by decide) (by omega)
      simp only [String.toList_append, String.toList_ofList]
      refine ⟨good_append (good_lit _ (by decide)) (good_toDigits (by decide) (by decide) _), ?_⟩
      simp; norm_num at hl; omega
  · by_cases h0 : b.toNat / 2 ^ 23 % 2 ^ 8 = 0
    · by_cases hm : b.toNat % 2 ^ 23 = 0
      · rw [F32Classifier.floatMag_f32_zero b h0 hm]; exact ⟨good_lit _ (by decide), by decide⟩
      · rw [F32ClassifierFinite.floatMag_f32_subnormal b h0 hm]
        obtain ⟨hg, hl⟩ := hex6 (b.toNat % 2 ^ 23 * 2) (by omega)
        obtain ⟨rg, rl⟩ := repr_small (-126) (by decide) (by decide)
        simp only [String.toList_append]
        refine ⟨good_append (good_append (good_lit _ (by decide)) hg)
          (good_append (good_lit _ (by decide)) rg), ?_⟩
        simp only [List.length_append, hl]
        have : ("0x0." : String).toList.length = 4 := by decide
        have : ("p" : String).toList.length = 1 := by decide
        omega
    · rw [F32ClassifierFinite.floatMag_f32_normal b (by omega) (by omega)]
      generalize hk : ((b.toNat / 2 ^ 23 % 2 ^ 8 : Nat) : Int) - 127 = k
      obtain ⟨hg, hl⟩ := hex6 (b.toNat % 2 ^ 23 * 2) (by omega)
      obtain ⟨rg, rl⟩ := repr_small k (by omega) (by omega)
      have h4 : ("0x1." : String).toList.length = 4 := by decide
      dsimp only
      split
      · simp only [String.toList_append]
        refine ⟨good_append (good_append (good_lit _ (by decide)) hg)
          (good_append (good_lit _ (by decide)) rg), ?_⟩
        simp only [List.length_append, hl]
        have : ("p" : String).toList.length = 1 := by decide
        omega
      · simp only [String.toList_append]
        refine ⟨good_append (good_append (good_lit _ (by decide)) hg)
          (good_append (good_lit _ (by decide)) rg), ?_⟩
        simp only [List.length_append, hl]
        have : ("p+" : String).toList.length = 2 := by decide
        have := repr_nonneg_len k (by omega) (by omega)
        omega

theorem text_ok (b : BitVec 32) :
    Good (F32ModuleLower.f32Text b).toList ∧ (F32ModuleLower.f32Text b).toList.length ≤ 16 := by
  obtain ⟨g, l⟩ := mag_ok b
  unfold F32ModuleLower.f32Text signedText
  split
  · simp only [String.toList_append]
    exact ⟨good_append (good_lit _ (by decide)) g, by simp; omega⟩
  · exact ⟨g, by omega⟩


/-! ## Pre-layout and layout -/

/-- The words of the body line. -/
def f32Words : TInstr → List String
  | .const (.f32 s) => ["f32.const", s]
  | _ => []

theorem lowered_eq (b : BitVec 32) :
    constF32Lowered (f32Text b) = { name := none, fields := [.types constF32Types,
      .func (some "f_0") constF32TypeUse [] [.const (.f32 (f32Text b))] ["run"] none] } := rfl

theorem bodyFixed_body (b : BitVec 32) : BodyFixed [.const (.f32 (f32Text b))] := bodyFixed_const _

theorem noIf (b : BitVec 32) :
    (constF32Lowered (f32Text b)).fields.any Wat.hasIfAnnotation = false := by
  rw [lowered_eq]
  simp only [List.any_cons, List.any_nil, (bodyFixed_body b).ifFree, Bool.or_false]
  rfl

theorem expandChecked (b : BitVec 32) :
    SugarExpand.expandChecked (constF32Lowered (f32Text b)) = .ok (constF32Lowered (f32Text b)) := by
  have h := bodyFixed_body b
  rw [lowered_eq]
  simp only [SugarExpand.expandChecked, SugarExpand.check,
    SugarExpand.check.checkFields, SugarExpand.check.checkField, h.check]
  simp only [bind, Except.bind, pure, Except.pure, SugarExpand.expand, List.map_cons,
    List.map_nil, SugarExpand.field, h.sugar]

theorem declareRefs (b : BitVec 32) :
    Resolve.declareRefs (constF32Lowered (f32Text b)) = constF32Lowered (f32Text b) := by
  rw [lowered_eq]
  simp [Resolve.declareRefs, Resolve.fieldImports, constF32Types, (bodyFixed_body b).refFree]

theorem aliases (b : BitVec 32) :
    Aliases.expand (constF32Lowered (f32Text b)) = .ok (constF32Lowered (f32Text b)) := by
  have h := bodyFixed_body b
  have htf : ∀ ds, Aliases.field ds (.types constF32Types) = .ok [.types constF32Types] := by
    intro ds
    simp [constF32Types, Aliases.field, Aliases.subType, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have htu : ∀ ds, Aliases.typeUse ds constF32TypeUse = .ok constF32TypeUse := by
    intro ds
    simp [constF32TypeUse, Aliases.typeUse, Aliases.funcType, Aliases.valType,
      Aliases.valTypeFuel, bind, Except.bind, pure, Except.pure, Functor.map, Except.map]
  have hf : ∀ ds, (constF32Lowered (f32Text b)).fields.mapM (Aliases.field ds) =
      .ok [[.types constF32Types],
        [.func (some "f_0") constF32TypeUse [] [.const (.f32 (f32Text b))] ["run"] none]] := by
    intro ds
    rw [lowered_eq]
    simp only [List.mapM_cons, List.mapM_nil]
    rw [htf]
    simp only [Aliases.field, htu, h.aliases, List.mapM_nil, bind, Except.bind,
      pure, Except.pure]
  simp only [Aliases.expand, hf, bind, Except.bind, pure, Except.pure]
  rfl

theorem flatAt_f32 (b : BitVec 32) :
    FlatAt 1 (.const (.f32 (f32Text b))) (f32Words (.const (.f32 (f32Text b)))) := by
  obtain ⟨g, l⟩ := text_ok b
  have hne : (f32Text b).toList ≠ [] := by
    intro h; unfold f32Text signedText at h
    split at h
    · simp at h
    · revert h
      simp only [floatMag, Decompile.Convert.floatMagnitude]
      split_ifs <;> simp <;> intro h <;> exact absurd h (by decide)
  exact
    { shape := rfl
      plain := by simp [Wat.plain, Wat.const, f32Words, flatText, pure, Except.pure]
      ne := by simp [f32Words]
      words := by
        simp only [f32Words, List.mem_cons, List.not_mem_nil, or_false]
        rintro w (rfl | rfl)
        · exact ⟨by decide, by decide⟩
        · exact ⟨hne, g⟩
      width := by
        simp only [f32Words, flatText, String.length_append]
        rw [String.length_toList] at l
        have : ("f32.const" : String).length = 9 := rfl
        have : (" " : String).length = 1 := rfl
        simp only [Wat.margin]
        omega }

theorem renderModule (b : BitVec 32) :
    Wat.renderModule .plain (constF32Lowered (f32Text b)) = .ok (constF32WatText b) := by
  have hflat := renderInstrs_flat 1 f32Words [.const (.f32 (f32Text b))]
    (by intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact flatAt_f32 b)
  unfold Wat.renderModule
  simp only [noIf b, Bool.and_false, Bool.false_eq_true, ↓reduceIte, expandChecked b,
    declareRefs b, aliases b, bind, Except.bind, pure, Except.pure]
  unfold Wat.renderInstrs at hflat
  cases hl : Wat.instrsLines 1 [.const (.f32 (f32Text b))] with
  | error e => rw [hl] at hflat; cases hflat
  | ok ls =>
    rw [hl] at hflat
    rw [lowered_eq]
    simp [Wat.fieldLines, hl, bind, Except.bind, pure, Except.pure,
      List.mapM_cons, List.mapM_nil, Except.map, constF32WatText, constF32HeaderText,
      constF32Header, String.append_assoc]
    have hj : String.join (List.map (fun l => l.render ++ "\n") ls) =
        (constF32BodyLine b).render ++ "\n" := by
      have := hflat
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at this
      rw [this]; simp [f32Words, flatText, constF32BodyLine]
    rw [hj]
    simp only [Wat.Line.render, String.append_assoc]
    rfl

theorem occModule_constF32 (b : BitVec 32) :
    occModule (constModuleAst .f32 (Convert.floatLit .f32 b)) = [] := by
  simp [constModuleAst, Convert.floatLit, Convert.L, Located.noLoc, occModule, occLocatedFields,
    occLocatedField, occField, occInstrs, occAttrs, occAttr, Convert.stringAttr, occOptInstr,
    Convert.mk, Instr.noLoc, Instr.ofDesc, occInstr, occDesc]
  split <;> simp [occInstr, occDesc]

theorem compileWat_render_constF32 (b : BitVec 32) :
    ∃ s, Render.render (constModuleAst .f32 (Convert.floatLit .f32 b)) = .ok s ∧
      Pipeline.compileWat {} .plain s.toUTF8 = .ok (constF32WatText b) := by
  obtain ⟨s, p, hr, hp, hrel⟩ := parseString_render_constF32 b
  have hsame : SameUpToLoc p (constModuleAst .f32 (Convert.floatLit .f32 b)) :=
    (sameUpToLoc_iff Loc.dummy).mpr (by rw [← hrel, relocModule_relocModule])
  obtain ⟨ls, lc, rfl⟩ := F32Pipeline.constF32AstAt_of_sameUpToLoc b hsame
  refine ⟨s, hr, ?_⟩
  rw [compileWat_of_parse_lower hp (openConds_of_sameUpToLoc hsame (occModule_constF32 b))
    (F32ModuleLower.lowerModule_constF32AstAt b ls lc)]
  erw [renderModule b]
  rfl

theorem plainWord_f32Text (b : BitVec 32) :
    PlainWord (f32Text b) ∧ (f32Text b).length ≤ 16 := by
  obtain ⟨g, l⟩ := text_ok b
  have hne : (f32Text b).toList ≠ [] := (flatAt_f32 b).words _ (by simp [f32Words]) |>.1
  exact ⟨⟨hne, g⟩, by rw [← String.length_toList]; exact l⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.F32Wat
