module

public import Silmaril.Wasm.Wax.Full.Fragment.Literal.Defs
public import Silmaril.Wasm.Text.Core.FunctionalTypes
public import Silmaril.Wasm.Tools.Wast.Json.Thms

/-! # Proofs: literal-encoding agreement

See `Silmaril.Wasm.Wax.Full.Fragment.Literal.Thms` for the statements.
-/

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Fragment.Literal.Proofs

open Silmaril Silmaril.Wasm Silmaril.Formats.SExpEncoding Silmaril.Formats.SExpEncoding.Wat
open Silmaril.Wasm.Wax.Full.Fragment.Literal

/-! ## Characters -/

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := by
  rw [Char.le_def, UInt32.le_iff_toNat_le]; rfl

theorem isDigit_iff (d : Char) : d.isDigit = true ↔ '0' ≤ d ∧ d ≤ '9' := by
  simp [Char.isDigit, Char.le_def]

theorem digit_ne {d : Char} (hd : '0' ≤ d ∧ d ≤ '9') : d ≠ '_' := by
  rintro rfl; exact absurd hd (by decide)

theorem hex_ne {d : Char} (hd : IsHexDigit d) : d ≠ '_' := by
  rintro rfl; exact absurd hd (by decide)

theorem dec_lt' {d : Char} (h : '0' ≤ d ∧ d ≤ '9') : d.toNat - 48 < 10 := by
  rw [char_le_iff, char_le_iff] at h
  have : ('0').toNat = 48 := rfl
  have : ('9').toNat = 57 := rfl
  omega

theorem dec_lt {d : Char} (h : '0' ≤ d ∧ d ≤ '9') : d.toNat - '0'.toNat < 10 := by
  rw [char_le_iff, char_le_iff] at h
  have : ('0').toNat = 48 := rfl
  have : ('9').toNat = 57 := rfl
  omega

theorem hex_lt (d : Char) : hexVal d < 16 := by
  have e0 : ('0').toNat = 48 := rfl
  have e9 : ('9').toNat = 57 := rfl
  have ea : ('a').toNat = 97 := rfl
  have ef : ('f').toNat = 102 := rfl
  have eA : ('A').toNat = 65 := rfl
  have eF : ('F').toNat = 70 := rfl
  unfold hexVal
  simp only [char_le_iff]
  split_ifs <;> omega

/-! ## The fragment's reader `Elab.intValue` -/

theorem digitValue_dec {d : Char} (h : '0' ≤ d ∧ d ≤ '9') :
    Wax.Elab.digitValue d = d.toNat - '0'.toNat := by
  simp [Wax.Elab.digitValue, h.1, h.2]

theorem digitValue_hex {d : Char} (h : IsHexDigit d) : Wax.Elab.digitValue d = hexVal d := by
  unfold Wax.Elab.digitValue hexVal IsHexDigit at *
  by_cases h1 : ('0' ≤ d ∧ d ≤ '9') <;> by_cases h2 : ('a' ≤ d ∧ d ≤ 'f') <;> simp_all

/-- The steps of `Elab.intValue`. -/
def decStep (n : Nat) (c : Char) : Nat := if c == '_' then n else n * 10 + Wax.Elab.digitValue c
def hexStep (n : Nat) (c : Char) : Nat := if c == '_' then n else n * 16 + Wax.Elab.digitValue c

theorem foldl_num {cs : Chars} {n : Nat} (h : Num cs n) : cs.foldl decStep 0 = n := by
  induction h with
  | one hd => simp [decStep, digitValue_dec hd, digit_ne hd]
  | snoc _ hd ih =>
    simp only [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, decStep, digit_ne hd,
      beq_iff_eq, ite_false, digitValue_dec hd]; omega
  | snocSep _ hd ih =>
    simp only [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, decStep, digit_ne hd,
      beq_iff_eq, ite_false, digitValue_dec hd, ite_true]; omega

theorem foldl_hex {cs : Chars} {n : Nat} (h : HexNum cs n) : cs.foldl hexStep 0 = n := by
  induction h with
  | one hd => simp [hexStep, digitValue_hex hd, hex_ne hd]
  | snoc _ hd ih =>
    simp only [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, hexStep, hex_ne hd,
      beq_iff_eq, ite_false, digitValue_hex hd]; omega
  | snocSep _ hd ih =>
    simp only [List.foldl_append, ih, List.foldl_cons, List.foldl_nil, hexStep, hex_ne hd,
      beq_iff_eq, ite_false, digitValue_hex hd, ite_true]; omega

theorem intValue_of_UN {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n) :
    Wax.Elab.intValue s = n := by
  obtain ⟨h | ⟨ds, hds, hh⟩, _⟩ := h
  · have hc := Text.Core.num_chars h
    unfold Wax.Elab.intValue
    split
    · rename_i ds' e
      exact absurd (hc 'x' (by rw [e]; simp)) (by decide)
    · exact foldl_num h
  · unfold Wax.Elab.intValue
    rw [hds]
    exact foldl_hex hh

/-! ## The full compiler's reader `Literal.int64?` -/

open Silmaril.Wasm.Wax.Full.Elab.Literal (digitVal digits int64?)

theorem digitVal_dec {d : Char} (h : '0' ≤ d ∧ d ≤ '9') :
    digitVal d = some (d.toNat - '0'.toNat) := by
  unfold digitVal
  simp only [(isDigit_iff d).mpr h, ↓reduceIte]

theorem digitVal_hex {d : Char} (h : IsHexDigit d) : digitVal d = some (hexVal d) := by
  unfold digitVal
  by_cases h1 : ('0' ≤ d ∧ d ≤ '9')
  · simp only [(isDigit_iff d).mpr h1, ↓reduceIte]
    simp [hexVal, h1.1, h1.2]
  · have hn : d.isDigit = false := by
      cases hd : d.isDigit
      · rfl
      · exact absurd ((isDigit_iff d).mp hd) h1
    simp only [hn, Bool.false_eq_true, ↓reduceIte]
    have ea : ('a').toNat = 97 := rfl
    have ef : ('f').toNat = 102 := rfl
    have eA : ('A').toNat = 65 := rfl
    have eF : ('F').toNat = 70 := rfl
    unfold hexVal IsHexDigit at *
    simp only [h1, ↓reduceIte]
    rcases h with h | h | h
    · exact absurd h h1
    · simp [h.1, h.2]
    · have h2 : ¬ ('a' ≤ d ∧ d ≤ 'f') := by
        simp only [char_le_iff] at h ⊢; omega
      simp [h2, h.1, h.2]

/-- The step of `digits`. -/
def step (base : Nat) (acc : Nat) (c : Char) : Option Nat :=
  (digitVal c).bind fun d => if d < base then some (acc * base + d) else none

theorem foldlM_num {cs : Chars} {n : Nat} (h : Num cs n) :
    (cs.filter (· != '_')).foldlM (step 10) 0 = some n ∧ cs.filter (· != '_') ≠ [] := by
  induction h with
  | one hd =>
    have := dec_lt' hd
    simp [step, digit_ne hd, digitVal_dec hd, this]
  | snoc _ hd ih =>
    obtain ⟨ih, ne⟩ := ih
    refine ⟨?_, by simp [List.filter_append, digit_ne hd]⟩
    rw [List.filter_append, List.foldlM_append, ih]
    have := dec_lt' hd
    simp [step, digit_ne hd, digitVal_dec hd, this]
    omega
  | snocSep _ hd ih =>
    obtain ⟨ih, ne⟩ := ih
    refine ⟨?_, by simp [List.filter_append, digit_ne hd]⟩
    rw [List.filter_append, List.foldlM_append, ih]
    have := dec_lt' hd
    simp [step, digit_ne hd, digitVal_dec hd, this]
    omega

theorem foldlM_hex {cs : Chars} {n : Nat} (h : HexNum cs n) :
    (cs.filter (· != '_')).foldlM (step 16) 0 = some n ∧ cs.filter (· != '_') ≠ [] := by
  induction h with
  | one hd =>
    simp [step, hex_ne hd, digitVal_hex hd, hex_lt]
  | snoc _ hd ih =>
    obtain ⟨ih, ne⟩ := ih
    refine ⟨?_, by simp [List.filter_append, hex_ne hd]⟩
    rw [List.filter_append, List.foldlM_append, ih]
    simp [step, hex_ne hd, digitVal_hex hd, hex_lt]
    omega
  | snocSep _ hd ih =>
    obtain ⟨ih, ne⟩ := ih
    refine ⟨?_, by simp [List.filter_append, hex_ne hd]⟩
    rw [List.filter_append, List.foldlM_append, ih]
    simp [step, hex_ne hd, digitVal_hex hd, hex_lt]
    omega

theorem digits_num {cs : Chars} {n : Nat} (h : Num cs n) : digits 10 cs = some n := by
  obtain ⟨h₁, h₂⟩ := foldlM_num h
  unfold digits
  simp only [List.isEmpty_iff, h₂, ↓reduceIte]
  exact h₁

theorem digits_hex {cs : Chars} {n : Nat} (h : HexNum cs n) : digits 16 cs = some n := by
  obtain ⟨h₁, h₂⟩ := foldlM_hex h
  unfold digits
  simp only [List.isEmpty_iff, h₂, ↓reduceIte]
  exact h₁

theorem int64?_of_UN {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n)
    (hN : N ≤ 64) : int64? s = some n := by
  obtain ⟨h | ⟨ds, hds, hh⟩, hlt⟩ := h
  · have hc := Text.Core.num_chars h
    have hlt' : n < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hN)
    unfold int64?
    split
    · rename_i r e
      exact absurd (hc 'x' (by rw [e]; simp)) (by decide)
    · rename_i r e
      exact absurd (hc 'X' (by rw [e]; simp)) (by decide)
    · show (digits 10 s.toList).bind _ = _
      rw [digits_num h]
      simpa using hlt'
  · have hlt' : n < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hN)
    unfold int64?
    rw [hds]
    show (digits 16 ds).bind _ = _
    rw [digits_hex hh]
    simpa using hlt'

/-! ## The full compiler's reader `Wast.intLit?` -/

theorem head?_of_unique {α : Type} {l : List α} {b : α} (hm : b ∈ l) (hu : ∀ x ∈ l, x = b) :
    l.head? = some b := by
  cases l with
  | nil => simp at hm
  | cons x xs => simp [hu x (by simp)]

theorem intLit?_of_IN {N : Nat} {s : String} {b : BitVec N} (h : Text.IN N s.toList b) :
    Tools.Wast.intLit? N s = some b := by
  unfold Tools.Wast.intLit?
  exact head?_of_unique (Text.ValuesExamples.in_iff.mp h)
    (fun _ hx => Text.Core.in_functional (Text.ValuesExamples.in_iff.mpr hx) h)

theorem intLit?_of_UN {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n) :
    Tools.Wast.intLit? N s = some (BitVec.ofNat N n) :=
  intLit?_of_IN (.inl ⟨n, h, rfl⟩)

theorem intLit?_neg {N : Nat} {s : String} {n : Nat} (h : Text.UN N s.toList n)
    (hn : n ≤ 2 ^ (N - 1)) :
    Tools.Wast.intLit? N ("-" ++ s) = some (BitVec.ofInt N (-(n : Int))) := by
  apply intLit?_of_IN
  refine .inr ⟨-(n : Int), ⟨['-'], s.toList, -1, n, by simp, .inr (.inr ⟨rfl, rfl⟩), h,
    by simp, ?_, ?_⟩, rfl⟩
  · have : ((n : Int)) ≤ ((2 ^ (N - 1) : Nat) : Int) := by exact_mod_cast hn
    push_cast at this; omega
  · have : (0 : Nat) < 2 ^ (N - 1) := Nat.two_pow_pos _
    have : (0 : Int) < 2 ^ (N - 1) := by exact_mod_cast this
    omega

/-! ## Agreement at one literal -/

theorem bv32 (b : BitVec 32) : (b.toNat.toUInt32).toBitVec = b := by simp
theorem bv64 (b : BitVec 64) : (b.toNat.toUInt64).toBitVec = b := by simp

theorem full_int (env : Resolve.Env) (ls : Resolve.Labels) (it : IntType) {s : String} {n : Nat}
    (h : Text.UN it.width s.toList n) :
    fullLitCore env ls (intFull it) s = some (.intConst it (BitVec.ofNat it.width n)) := by
  have hl := intLit?_of_UN h
  cases it
  · have hb : ∀ x : UInt32, Bridge.toCoreInstr (.const (.i32 x)) = .ok (.intConst .i32 x.toBitVec) :=
      fun _ => rfl
    simp only [IntType.width] at hl
    simp only [fullLitCore, intFull, Lower.const, Except.toOption, Option.bind_some, litInstrCore,
      Resolve.plain, Resolve.const, Resolve.intBits, hl]
    simp [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, hb, IntType.width]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  · have hb : ∀ x : UInt64, Bridge.toCoreInstr (.const (.i64 x)) = .ok (.intConst .i64 x.toBitVec) :=
      fun _ => rfl
    simp only [IntType.width] at hl
    simp only [fullLitCore, intFull, Lower.const, Except.toOption, Option.bind_some, litInstrCore,
      Resolve.plain, Resolve.const, Resolve.intBits, hl]
    simp [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, hb, IntType.width]
    congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem frag_int (env : Wax.Elab.Env) (st : Wax.Elab.St) (it : IntType) {s : String} {n : Nat}
    (h : Text.UN it.width s.toList n) :
    fragLit (.num (.int it)) false s false env st =
      some ([.intConst it (BitVec.ofNat it.width n)], st) := by
  have hv := intValue_of_UN h
  have hlt := h.2
  simp [fragLit, Wax.Elab.literal, hv, Nat.not_le.mpr hlt, BitVec.ofInt_natCast]
  rfl

theorem full_int_neg (env : Resolve.Env) (ls : Resolve.Labels) (it : IntType) {s : String} {n : Nat}
    (h : Text.UN it.width s.toList n) (hn : n ≤ 2 ^ (it.width - 1)) :
    fullLitCore env ls (intFull it) ("-" ++ s) =
      some (.intConst it (BitVec.ofInt it.width (-(n : Int)))) := by
  have hl := intLit?_neg h hn
  cases it
  · have hb : ∀ x : UInt32, Bridge.toCoreInstr (.const (.i32 x)) = .ok (.intConst .i32 x.toBitVec) :=
      fun _ => rfl
    simp only [IntType.width] at hl
    simp only [fullLitCore, intFull, Lower.const, Except.toOption, Option.bind_some, litInstrCore,
      Resolve.plain, Resolve.const, Resolve.intBits, hl]
    simp [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, hb, IntType.width]
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
  · have hb : ∀ x : UInt64, Bridge.toCoreInstr (.const (.i64 x)) = .ok (.intConst .i64 x.toBitVec) :=
      fun _ => rfl
    simp only [IntType.width] at hl
    simp only [fullLitCore, intFull, Lower.const, Except.toOption, Option.bind_some, litInstrCore,
      Resolve.plain, Resolve.const, Resolve.intBits, hl]
    simp [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, hb, IntType.width]
    congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

theorem negFits_iff (it : IntType) {s : String} {n : Nat} (h : Text.UN it.width s.toList n) :
    Lower.negFits it.width s = decide (n ≤ 2 ^ (it.width - 1)) := by
  have h64 : it.width ≤ 64 := by cases it <;> decide
  simp [Lower.negFits, int64?_of_UN h h64]

theorem frag_int_neg_fits (env : Wax.Elab.Env) (st : Wax.Elab.St) (it : IntType) {s : String}
    {n : Nat} (h : Text.UN it.width s.toList n) (hn : n ≤ 2 ^ (it.width - 1)) :
    fragLit (.num (.int it)) false s true env st =
      some ([.intConst it (BitVec.ofInt it.width (-(n : Int)))], st) := by
  have hv := intValue_of_UN h
  have hlt := h.2
  simp [fragLit, Wax.Elab.literal, hv, Nat.not_le.mpr hlt, Nat.not_lt.mpr hn]
  rfl

theorem frag_int_neg_wraps (env : Wax.Elab.Env) (st : Wax.Elab.St) (it : IntType) {s : String}
    {n : Nat} (h : Text.UN it.width s.toList n) (hn : 2 ^ (it.width - 1) < n) :
    fragLit (.num (.int it)) false s true env st =
      some ([.intConst it 0, .intConst it (BitVec.ofNat it.width n), .intBinOp it .sub], st) := by
  have hv := intValue_of_UN h
  have hlt := h.2
  simp [fragLit, Wax.Elab.literal, hv, Nat.not_le.mpr hlt, hn]
  rfl

theorem zero_UN (N : Nat) : Text.UN N "0".toList 0 :=
  ⟨.inl (by simpa using (Num.one (d := '0') (by decide))), Nat.two_pow_pos N⟩

theorem full_int_neg_wraps (env : Resolve.Env) (ls : Resolve.Labels) (it : IntType) {s : String}
    {n : Nat} (h : Text.UN it.width s.toList n) :
    fullNegWrapCore env ls (intFull it) s =
      some [.intConst it 0, .intConst it (BitVec.ofNat it.width n), .intBinOp it .sub] := by
  have hc := full_int env ls it h
  have h0 := full_int env ls it (zero_UN it.width)
  cases it
  · have hsub : litInstrCore env ls (.binOp (.i32 .sub)) = some (.intBinOp .i32 .sub) := rfl
    simp only [fullLitCore, intFull, Except.toOption] at hc h0
    simp only [fullNegWrapCore, intFull, Lower.const, Lower.negCode, Except.toOption]
    simp only [Lower.const, Option.bind_some] at hc h0
    simp [List.mapM_cons, hc, h0, hsub]
  · have hsub : litInstrCore env ls (.binOp (.i64 .sub)) = some (.intBinOp .i64 .sub) := rfl
    simp only [fullLitCore, intFull, Except.toOption] at hc h0
    simp only [fullNegWrapCore, intFull, Lower.const, Lower.negCode, Except.toOption]
    simp only [Lower.const, Option.bind_some] at hc h0
    simp [List.mapM_cons, hc, h0, hsub]

/-! ## Floats -/

theorem fnCands_head {t : FloatType} {x : String} {b : BitVec t.width} (h : Text.FN t x.toList b) :
    (Text.ValuesExamples.fnCands t x.toList).head? = some b :=
  head?_of_unique (Text.ValuesExamples.fn_iff.mp h)
    (fun _ hy => Text.Core.fn_functional (Text.ValuesExamples.fn_iff.mpr hy) h)

theorem frag_float (env : Wax.Elab.Env) (st : Wax.Elab.St) (ft : FloatType) (isFloat neg : Bool)
    {s : String} {b : BitVec ft.width}
    (h : Text.FN ft (if neg then "-" ++ s else s).toList b) :
    fragLit (.num (.float ft)) isFloat s neg env st = some ([.floatConst ft b], st) := by
  have hh := fnCands_head h
  simp [fragLit, Wax.Elab.literal, Wax.Elab.floatBits, hh]
  rfl

theorem full_float (env : Resolve.Env) (ls : Resolve.Labels) (ft : FloatType) {x : String}
    {b b' : BitVec ft.width} (h : Text.FN ft x.toList b)
    (hf : Tools.Wast.floatLitFast? ft x = some b') :
    fullLitCore env ls (floatFull ft) x = some (.floatConst ft b) := by
  have e : b' = b := Text.Core.fn_functional (Tools.Wast.floatLitFast?_sound hf) h
  subst e
  cases ft
  · have hb : ∀ y : UInt32, Bridge.toCoreInstr (.const (.f32 y)) = .ok (.floatConst .f32 y.toBitVec) :=
      fun _ => rfl
    simp only [fullLitCore, floatFull, Lower.const, Except.toOption, Option.bind_some, litInstrCore,
      Resolve.plain, Resolve.const, Resolve.floatBits, hf]
    simp [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, hb]
    congr 1; apply BitVec.eq_of_toNat_eq; simp; exact Nat.mod_eq_of_lt b'.isLt
  · have hb : ∀ y : UInt64, Bridge.toCoreInstr (.const (.f64 y)) = .ok (.floatConst .f64 y.toBitVec) :=
      fun _ => rfl
    simp only [fullLitCore, floatFull, Lower.const, Except.toOption, Option.bind_some, litInstrCore,
      Resolve.plain, Resolve.const, Resolve.floatBits, hf]
    simp [Functor.map, Except.map, bind, Except.bind, pure, Except.pure, hb]
    congr 1; apply BitVec.eq_of_toNat_eq; simp; exact Nat.mod_eq_of_lt b'.isLt
end Silmaril.Wasm.Wax.Full.Fragment.Literal.Proofs
