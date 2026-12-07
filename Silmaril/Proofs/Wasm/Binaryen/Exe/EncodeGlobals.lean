module

public import Silmaril.Wasm.Binaryen.Exe.Encode
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeModuleEncode.Thms

@[expose] public section

namespace Silmaril.Proofs.Wasm.Binaryen.Exe.EncodeGlobals

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe

private theorem encU_le_five {n : Nat} (h : n < 2 ^ 32) : (encU n).length ≤ 5 :=
  Wax.Full.Decompile.Param.encIdx_length_le_five (k := .global) ⟨⟨n, h⟩⟩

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
  have := Wax.Full.Decompile.Param.encS_toInt_i32_length_le b
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem i64Const_length_le (b : BitVec 64) : ([0x42] ++ encS b.toInt ++ [0x0B]).length ≤ 12 := by
  have := Wax.Full.Decompile.Param.encS_toInt_i64_length_le b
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

private theorem sum_map_const {α : Type} (c : Nat) :
    ∀ xs : List α, (xs.map fun _ => c).sum = c * xs.length
  | [] => by simp
  | _ :: xs => by
      simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_const c xs]
      rw [Nat.mul_succ]
      omega

theorem encVec_globals_ok_le (gs : List Global) (hlen : gs.length < 2 ^ 32)
    (hc : ∀ g ∈ gs, (∃ v : NumType, g.type.value = .num v) ∧
      ((∃ t b, g.init = [.intConst t b]) ∨ (∃ t b, g.init = [.floatConst t b]) ∨
        (∃ x, g.init = [.globalGet x]))) :
    ∃ body, encVec encGlobal gs = .ok (encU gs.length ++ body) ∧
      body.length ≤ 14 * gs.length ∧ (encU gs.length ++ body).length ≤ 5 + 14 * gs.length := by
  obtain ⟨body, -, hvec, lbody, ltot⟩ :=
    Wax.Full.Decompile.Param.encVec_ok_le encGlobal (fun _ => 14) gs hlen
      (fun g hg => encGlobal_const_ok_le g (hc g hg).1 (hc g hg).2)
  rw [sum_map_const] at lbody ltot
  exact ⟨body, hvec, lbody, ltot⟩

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
  refine ⟨_, hvec, ltot, Wax.Full.Decompile.Param.encSection_eq_of_ne hcnt hvlen, ?_⟩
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
