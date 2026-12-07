module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.Num.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.FlatLineLex.Defs
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32Wat
public import Silmaril.Proofs.Wasm.Wax.Full.Decompile.ParamF32WatReadback
import all Init.Data.Repr

@[expose] public section

/-! # Proofs: the decompiler's float spelling is one plain WAT word, both widths -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter

open Silmaril.Wasm Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile.Param
open Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat

/-- The decompiler's text of the float with bits `b` (as `FloatSpellingReader.spelling`). -/
abbrev spelling (t : FloatType) (b : BitVec t.width) : String :=
  signedText (floatNeg (Text.exponBits t) (Text.signifBits t) b.toNat)
    (floatMag (Text.exponBits t) (Text.signifBits t) b.toNat)

/-- A character of a plain word that is not the identifier sigil. -/
def W (c : Char) : Prop := IsIdChar c ∧ c ≠ '$'

instance : DecidablePred W := fun c => by unfold W; infer_instance

def AllW (L : List Char) : Prop := ∀ c ∈ L, W c

theorem allW_append {a b : List Char} (ha : AllW a) (hb : AllW b) : AllW (a ++ b) := by
  intro c hc; rcases List.mem_append.mp hc with h | h; exact ha c h; exact hb c h

theorem allW_lit (s : String) (h : decide (∀ c ∈ s.toList, W c) = true) : AllW s.toList := by
  unfold AllW; exact of_decide_eq_true h

theorem allW_toDigits {b : Nat} (hb : 1 < b) (hb16 : b ≤ 16) (n : Nat) :
    AllW (Nat.toDigits b n) := fun c hc =>
  ⟨F32Wat.good_toDigits hb hb16 n c hc,
    fun e => F32WatReadback.dollar_toDigits hb hb16 n (e ▸ hc)⟩

theorem allW_hex (w n : Nat) : AllW (Decompile.Convert.hexDigits w n).toList := by
  simp only [Decompile.Convert.hexDigits, String.toList_append, String.toList_ofList]
  refine allW_append (fun c hc => ?_) (allW_toDigits (by decide) (by decide) n)
  rw [List.eq_of_mem_replicate hc]; decide

theorem allW_repr (k : Int) : AllW k.repr.toList := by
  rw [Int.repr_eq_ite]
  split
  · rw [Nat.toList_repr]; exact allW_toDigits (by decide) (by decide) _
  · rw [String.toList_append, Nat.toList_repr]
    exact allW_append (allW_lit _ (by decide)) (allW_toDigits (by decide) (by decide) _)

theorem allW_spelling (t : FloatType) (b : BitVec t.width) : AllW (spelling t b).toList := by
  have ts : ∀ s : String, toString s = s := fun _ => rfl
  have hm : ∀ e m bits, AllW (Decompile.Convert.floatMagnitude e m bits).toList := by
    intro e m bits
    simp only [Decompile.Convert.floatMagnitude]
    split_ifs <;> (try simp only [ts, Int.toString_eq_repr, String.toList_append,
      String.toList_ofList]) <;>
      first
      | exact allW_lit _ (by decide)
      | exact allW_append (allW_lit _ (by decide)) (allW_toDigits (by decide) (by decide) _)
      | exact allW_append (allW_append (allW_lit _ (by decide)) (allW_hex _ _))
          (allW_append (allW_lit _ (by decide)) (allW_repr _))
  unfold spelling signedText floatMag
  split
  · rw [String.toList_append]; exact allW_append (allW_lit _ (by decide)) (hm _ _ _)
  · exact hm _ _ _

theorem hex_len (w n : Nat) (hw : 1 ≤ w) (hn : n < 16 ^ w) :
    (Decompile.Convert.hexDigits w n).toList.length = w := by
  have := F32Wat.len_toDigits_le (by decide : 1 < 16) n w hw hn
  simp [Decompile.Convert.hexDigits]; omega

theorem repr_len (k : Int) (h1 : -10000 < k) (h2 : k < 10000) : k.repr.toList.length ≤ 5 := by
  rw [Int.repr_eq_ite]
  split
  · rw [Nat.toList_repr]
    have := F32Wat.len_toDigits_le (by decide : 1 < 10) k.toNat 4 (by decide) (by omega)
    omega
  · rw [String.toList_append, Nat.toList_repr]
    have := F32Wat.len_toDigits_le (by decide : 1 < 10) (-k).toNat 4 (by decide) (by omega)
    simp; omega

theorem tail_len (pre q : String) (w n : Nat) (k : Int) (hpre : pre.toList.length ≤ 4)
    (hq : q.toList.length ≤ 2) (hw : 1 ≤ w) (hwb : w ≤ 13) (hn : n < 16 ^ w)
    (h1 : -10000 < k) (h2 : k < 10000) :
    (pre.toList ++ (Decompile.Convert.hexDigits w n).toList ++ (q.toList ++ k.repr.toList)).length
      ≤ 24 := by
  have := repr_len k h1 h2
  simp only [List.length_append, hex_len w n hw hn]; omega

-- One tactic script serves every branch; in some branches `norm_num` already closes the goal.
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
theorem mag_len (e m bits : Nat) (hem : (e = 8 ∧ m = 23) ∨ (e = 11 ∧ m = 52)) :
    (Decompile.Convert.floatMagnitude e m bits).toList.length ≤ 24 := by
  have ts : ∀ s : String, toString s = s := fun _ => rfl
  rcases hem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hman := Nat.mod_lt bits (show 0 < 2 ^ 23 by norm_num)
    have hexp := Nat.mod_lt (bits / 2 ^ 23) (show 0 < 2 ^ 8 by norm_num)
    simp only [Decompile.Convert.floatMagnitude]
    split_ifs <;> (try simp only [ts, Int.toString_eq_repr, String.toList_append,
      String.toList_ofList]) <;>
      first
      | decide
      | (have := F32Wat.len_toDigits_le (by decide : 1 < 16) (bits % 2 ^ 23) 13 (by decide)
          (by norm_num at hman ⊢ <;> omega)
         have : ("nan:0x" : String).toList.length = 6 := by decide
         simp only [List.length_append]; omega)
      | exact tail_len _ _ _ _ _ (by decide) (by decide) (by norm_num) (by norm_num)
          (by norm_num at hman ⊢ <;> omega) (by norm_num at hexp ⊢ <;> omega)
          (by norm_num at hexp ⊢ <;> omega)
  · have hman := Nat.mod_lt bits (show 0 < 2 ^ 52 by norm_num)
    have hexp := Nat.mod_lt (bits / 2 ^ 52) (show 0 < 2 ^ 11 by norm_num)
    simp only [Decompile.Convert.floatMagnitude]
    split_ifs <;> (try simp only [ts, Int.toString_eq_repr, String.toList_append,
      String.toList_ofList]) <;>
      first
      | decide
      | (have := F32Wat.len_toDigits_le (by decide : 1 < 16) (bits % 2 ^ 52) 13 (by decide)
          (by norm_num at hman ⊢ <;> omega)
         have : ("nan:0x" : String).toList.length = 6 := by decide
         simp only [List.length_append]; omega)
      | exact tail_len _ _ _ _ _ (by decide) (by decide) (by norm_num) (by norm_num)
          (by norm_num at hman ⊢ <;> omega) (by norm_num at hexp ⊢ <;> omega)
          (by norm_num at hexp ⊢ <;> omega)

theorem mag_ne (e m bits : Nat) : (Decompile.Convert.floatMagnitude e m bits).toList ≠ [] := by
  simp only [Decompile.Convert.floatMagnitude]
  split_ifs <;> simp <;> intro h <;> exact absurd h (by decide)

theorem em (t : FloatType) :
    (Text.exponBits t = 8 ∧ Text.signifBits t = 23) ∨ (Text.exponBits t = 11 ∧ Text.signifBits t = 52) := by
  cases t
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem spelling_len (t : FloatType) (b : BitVec t.width) : (spelling t b).length ≤ 25 := by
  rw [← String.length_toList]
  have := mag_len _ _ ((b.toNat) % 2 ^ (Text.exponBits t + Text.signifBits t)) (em t)
  unfold spelling signedText floatMag
  split
  · rw [String.toList_append, List.length_append]
    have : ("-" : String).toList.length = 1 := by decide
    omega
  · omega

theorem spelling_ne (t : FloatType) (b : BitVec t.width) : (spelling t b).toList ≠ [] := by
  unfold spelling signedText floatMag
  split
  · simp
  · exact mag_ne _ _ _

theorem plainWord_spelling (t : FloatType) (b : BitVec t.width) : PlainWord (spelling t b) :=
  ⟨spelling_ne t b, fun c hc => (allW_spelling t b c hc).1⟩

theorem classify_spelling (t : FloatType) (b : BitVec t.width) :
    classify (spelling t b).toList = .sym (spelling t b) := by
  have hne := spelling_ne t b
  have hw := allW_spelling t b
  generalize hc : (spelling t b).toList = cs at hne hw
  have hs : spelling t b = String.ofList cs := by rw [← hc, String.ofList_toList]
  rw [hs]
  match cs, hne, hw with
  | [c], _, _ => rfl
  | c :: d :: ds, _, hw =>
    have : c ≠ '$' := (hw c (by simp)).2
    simp [classify, this]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.FloatSpellingPrinter
