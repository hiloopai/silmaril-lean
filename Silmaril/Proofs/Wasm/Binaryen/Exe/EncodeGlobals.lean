module

public import Silmaril.Wasm.Binaryen.Exe.Encode

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeGlobals

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

/-! ## Local LEB128 and envelope facts -/

private theorem encU_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 := by
  rw [encU]
  split
  · simp
  · rw [encU]
    split
    · simp
    · rw [encU]
      split
      · simp
      · rw [encU]
        split
        · simp
        · rw [encU]
          split
          · simp
          · omega

private theorem encS_length_le (k : Nat) :
    ∀ i : Int, -(64 * 128 ^ k : Int) ≤ i → i < 64 * 128 ^ k → (encS i).length ≤ k + 1 := by
  induction k with
  | zero =>
    intro i h1 h2
    rw [encS]
    simp only [Int.pow_zero, Int.mul_one] at h1 h2
    simp [h1, h2]
  | succ k ih =>
    intro i h1 h2
    rw [encS]
    split
    · simp
    · rw [Int.pow_succ] at h1 h2
      have := ih (i / 128) (by omega) (by omega)
      simp only [List.length_cons]
      omega

private theorem encS_i32_length_le (b : BitVec 32) : (encS b.toInt).length ≤ 5 := by
  have h1 : -(2 : Int) ^ 32 ≤ 2 * b.toInt := BitVec.le_two_mul_toInt
  have h2 : 2 * b.toInt < (2 : Int) ^ 32 := BitVec.two_mul_toInt_lt
  exact encS_length_le 4 b.toInt (by omega) (by omega)

private theorem encS_i64_length_le (b : BitVec 64) : (encS b.toInt).length ≤ 10 := by
  have h1 : -(2 : Int) ^ 64 ≤ 2 * b.toInt := BitVec.le_two_mul_toInt
  have h2 : 2 * b.toInt < (2 : Int) ^ 64 := BitVec.two_mul_toInt_lt
  exact encS_length_le 9 b.toInt (by omega) (by omega)

private theorem encU32_ok {n : Nat} (h : n < 2 ^ 32) : encU32 n = .ok (encU n) := by
  simp only [encU32, h, ↓reduceIte]
  rfl

private theorem encSection_eq_of_ne {n : UInt8} {c : Nat} {body : List UInt8} (hc : c ≠ 0)
    (h : body.length < 2 ^ 32) :
    encSection n c body = .ok ([n] ++ encU body.length ++ body) := by
  simp only [encSection, hc, ↓reduceIte, encU32_ok h]
  rfl

private theorem encList_ok_le {α : Type} (f : α → Except String (List UInt8)) (c : Nat) :
    ∀ xs : List α, (∀ a ∈ xs, ∃ b, f a = .ok b ∧ b.length ≤ c) →
      ∃ bs, encList f xs = .ok bs ∧ bs.length ≤ c * xs.length
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: xs, h => by
    obtain ⟨b, hb, lb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs, lbs⟩ := encList_ok_le f c xs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨b ++ bs, ?_, ?_⟩
    · simp only [encList, hb, hbs]
      rfl
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]
      omega

private theorem encVec_ok_le {α : Type} (f : α → Except String (List UInt8)) (c : Nat)
    (xs : List α) (hlen : xs.length < 2 ^ 32) (h : ∀ a ∈ xs, ∃ b, f a = .ok b ∧ b.length ≤ c) :
    ∃ bs, encVec f xs = .ok (encU xs.length ++ bs) ∧ bs.length ≤ c * xs.length ∧
      (encU xs.length ++ bs).length ≤ 5 + c * xs.length := by
  obtain ⟨bs, hbs, lbs⟩ := encList_ok_le f c xs h
  refine ⟨bs, ?_, lbs, ?_⟩
  · simp only [encVec, encU32_ok hlen, hbs]
    rfl
  · have := encU_le_five hlen
    simp only [List.length_append]
    omega

/-! ## Global indices -/

theorem encInstrs_globalGet (k : Fin (2 ^ 32)) :
    encInstrs [.globalGet ⟨k⟩] = .ok ([0x23] ++ encU k.val) := by
  simp [encInstrs, encInstr, encIdx, Idx.toNat]
  rfl

theorem encInstrs_globalSet (k : Fin (2 ^ 32)) :
    encInstrs [.globalSet ⟨k⟩] = .ok ([0x24] ++ encU k.val) := by
  simp [encInstrs, encInstr, encIdx, Idx.toNat]
  rfl

theorem globalIdx_length_le (op : UInt8) (k : Fin (2 ^ 32)) :
    ([op] ++ encU k.val).length ≤ 6 := by
  have := encU_le_five k.isLt
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-! ## Constant initializers -/

theorem encExpr_i32Const (b : BitVec 32) :
    encExpr [.intConst .i32 b] = .ok ([0x41] ++ encS b.toInt ++ [0x0B]) := by
  simp [encExpr, encInstrs, encInstr, intTypeBase]
  rfl

theorem encExpr_i64Const (b : BitVec 64) :
    encExpr [.intConst .i64 b] = .ok ([0x42] ++ encS b.toInt ++ [0x0B]) := by
  simp [encExpr, encInstrs, encInstr, intTypeBase]
  rfl

theorem encExpr_f32Const (b : BitVec 32) :
    encExpr [.floatConst .f32 b] = .ok ([0x43] ++ encLE 4 b.toNat ++ [0x0B]) := by
  simp [encExpr, encInstrs, encInstr, floatTypeBase, encFloatBits]
  rfl

theorem encExpr_f64Const (b : BitVec 64) :
    encExpr [.floatConst .f64 b] = .ok ([0x44] ++ encLE 8 b.toNat ++ [0x0B]) := by
  simp [encExpr, encInstrs, encInstr, floatTypeBase, encFloatBits]
  rfl

theorem encExpr_globalGet (k : Fin (2 ^ 32)) :
    encExpr [.globalGet ⟨k⟩] = .ok ([0x23] ++ encU k.val ++ [0x0B]) := by
  simp [encExpr, encInstrs_globalGet]

private theorem encLE_length : ∀ (n x : Nat), (encLE n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [encLE, encLE_length n]

theorem i32Const_length_le (b : BitVec 32) : ([0x41] ++ encS b.toInt ++ [0x0B]).length ≤ 7 := by
  have := encS_i32_length_le b
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem i64Const_length_le (b : BitVec 64) : ([0x42] ++ encS b.toInt ++ [0x0B]).length ≤ 12 := by
  have := encS_i64_length_le b
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem f32Const_length (b : BitVec 32) : ([0x43] ++ encLE 4 b.toNat ++ [0x0B]).length = 6 := by
  simp [encLE_length]

theorem f64Const_length (b : BitVec 64) : ([0x44] ++ encLE 8 b.toNat ++ [0x0B]).length = 10 := by
  simp [encLE_length]

theorem globalGetExpr_length_le (k : Fin (2 ^ 32)) :
    ([0x23] ++ encU k.val ++ [0x0B]).length ≤ 7 := by
  have := encU_le_five k.isLt
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- Every constant initializer (an integer or float constant, or `global.get`) encodes within
12 bytes. -/
theorem encExpr_const_ok_le (e : Expr)
    (h : (∃ t b, e = [.intConst t b]) ∨ (∃ t b, e = [.floatConst t b]) ∨
      (∃ x, e = [.globalGet x])) :
    ∃ bs, encExpr e = .ok bs ∧ bs.length ≤ 12 := by
  rcases h with ⟨t, b, rfl⟩ | ⟨t, b, rfl⟩ | ⟨⟨k⟩, rfl⟩
  · cases t
    · exact ⟨_, encExpr_i32Const b, by have := i32Const_length_le b; omega⟩
    · exact ⟨_, encExpr_i64Const b, i64Const_length_le b⟩
  · cases t
    · exact ⟨_, encExpr_f32Const b, by simp [encLE_length]⟩
    · exact ⟨_, encExpr_f64Const b, by simp [encLE_length]⟩
  · exact ⟨_, encExpr_globalGet k, by have := globalGetExpr_length_le k; omega⟩

/-! ## One global -/

theorem encGlobal_int (mu : Mutability) (t : IntType) (e : Expr) (be : List UInt8)
    (h : encExpr e = .ok be) :
    encGlobal ⟨⟨mu, .num (.int t)⟩, e⟩ = .ok ([encIntType t, encMut mu] ++ be) := by
  simp only [encGlobal, encValType, h]
  rfl

theorem encGlobal_float (mu : Mutability) (t : FloatType) (e : Expr) (be : List UInt8)
    (h : encExpr e = .ok be) :
    encGlobal ⟨⟨mu, .num (.float t)⟩, e⟩ = .ok ([encFloatType t, encMut mu] ++ be) := by
  simp only [encGlobal, encValType, h]
  rfl

theorem encGlobal_const_ok_le (g : Global) (hv : ∃ v : NumType, g.type.value = .num v)
    (hi : (∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
      (∃ x, g.init = [.globalGet x])) :
    ∃ bs, encGlobal g = .ok bs ∧ bs.length ≤ 14 := by
  obtain ⟨be, hbe, lbe⟩ := encExpr_const_ok_le g.init hi
  obtain ⟨⟨mu, val⟩, e⟩ := g
  obtain ⟨v, hv⟩ := hv
  simp only at hv
  subst hv
  have hl : ∀ a c : UInt8, ([a, c] ++ be).length ≤ 14 := by
    intro a c
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  cases v with
  | int t => exact ⟨_, encGlobal_int mu t e be hbe, hl _ _⟩
  | float t => exact ⟨_, encGlobal_float mu t e be hbe, hl _ _⟩

/-! ## The global section -/

theorem encVec_globals_ok_le (gs : List Global) (hlen : gs.length < 2 ^ 32)
    (hc : ∀ g ∈ gs, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x]))) :
    ∃ body, encVec encGlobal gs = .ok (encU gs.length ++ body) ∧
      body.length ≤ 14 * gs.length ∧ (encU gs.length ++ body).length ≤ 5 + 14 * gs.length := by
  exact encVec_ok_le encGlobal 14 gs hlen
    (fun g hg => encGlobal_const_ok_le g (hc g hg).1 (hc g hg).2)

theorem encGlobalSection_ok (gs : List Global) (hne : gs ≠ [])
    (hframe : 5 + 14 * gs.length < 2 ^ 32)
    (hc : ∀ g ∈ gs, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x]))) :
    ∃ vec, encVec encGlobal gs = .ok vec ∧ vec.length ≤ 5 + 14 * gs.length ∧
      encSection 6 gs.length vec = .ok ([6] ++ encU vec.length ++ vec) ∧
      ([6] ++ encU vec.length ++ vec).length ≤ 11 + 14 * gs.length := by
  have hlen : gs.length < 2 ^ 32 := by omega
  obtain ⟨body, hvec, -, ltot⟩ := encVec_globals_ok_le gs hlen hc
  have hvlen : (encU gs.length ++ body).length < 2 ^ 32 := by omega
  have hcnt : gs.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  refine ⟨_, hvec, ltot, encSection_eq_of_ne hcnt hvlen, ?_⟩
  have := encU_le_five hvlen
  simp only [List.length_append, List.length_cons, List.length_nil] at this ltot ⊢
  omega

theorem encGlobalSection_nil :
    encVec encGlobal ([] : List Global) = .ok [0] ∧ encSection 6 0 [0] = .ok [] := by
  have h0 : encU 0 = [0] := by decide +kernel
  refine ⟨?_, rfl⟩
  simp [encVec, encU32, encList, h0]
  rfl

end Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeGlobals
