module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.XTreeEncode.Defs
public import Silmaril.Wasm.Binaryen.Exe.EncodeInstrsAppendThms
public import Silmaril.Wasm.Binaryen.Exe.FloatEncodeSound
public import Silmaril.Wasm.Wax.Full.Decompile.Param.DEncode.Thms

@[expose] public section

/-! # Proofs: production `encInstrs` on `XTree` code, with byte bounds

LEB128 length facts first, then one lemma per instruction kind, then the framing of `block` and
`if`, then the mutual induction over `XTree` and `List XTree`, then write statements, then the
encoder guard from typing. `encU_length_le_five` and the wide `local.get`/`local.set` lemmas are
reused from the `DEncode.Thms` header. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode

open Silmaril.Wasm
open Silmaril.Wasm.Binaryen.Exe
open Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## LEB128 lengths -/

theorem idx_encU_le_five (k : Nat) : (encU (Convert.idx k).val).length ≤ 5 :=
  encU_length_le_five (Convert.idx k).isLt

theorem encS_length_le (k : Nat) :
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

theorem encS_toInt_length_le (t : IntType) (b : BitVec t.width) :
    (encS b.toInt).length + 1 ≤ sConstBound t := by
  cases t with
  | i32 =>
    have h1 : -(2 : Int) ^ 32 ≤ 2 * b.toInt := BitVec.le_two_mul_toInt
    have h2 : 2 * b.toInt < (2 : Int) ^ 32 := BitVec.two_mul_toInt_lt
    have := encS_length_le 4 b.toInt (by omega) (by omega)
    simp only [sConstBound]; omega
  | i64 =>
    have h1 : -(2 : Int) ^ 64 ≤ 2 * b.toInt := BitVec.le_two_mul_toInt
    have h2 : 2 * b.toInt < (2 : Int) ^ 64 := BitVec.two_mul_toInt_lt
    have := encS_length_le 9 b.toInt (by omega) (by omega)
    simp only [sConstBound]; omega

/-! ## Bounded encodings -/

theorem ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f : Except ε β) = f a := rfl

theorem pure_ok {ε α : Type} (a : α) : (pure a : Except ε α) = .ok a := rfl

/-- `is` encodes to at most `n` bytes. -/
def EncLe (is : List Instr) (n : Nat) : Prop :=
  ∃ bs, encInstrs is = .ok bs ∧ bs.length ≤ n

theorem EncLe.mono {is : List Instr} {m n : Nat} (h : EncLe is m) (hmn : m ≤ n) : EncLe is n :=
  let ⟨bs, he, hl⟩ := h
  ⟨bs, he, Nat.le_trans hl hmn⟩

theorem EncLe.append {xs ys : List Instr} {m n k : Nat} (hx : EncLe xs m) (hy : EncLe ys n)
    (hk : m + n ≤ k) : EncLe (xs ++ ys) k :=
  let ⟨a, ha, la⟩ := hx
  let ⟨b, hb, lb⟩ := hy
  ⟨a ++ b, encInstrs_append_ok ha hb, by simp only [List.length_append]; omega⟩

theorem EncLe.nil : EncLe [] 0 := ⟨[], rfl, Nat.le_refl _⟩

theorem encInstrs_single {i : Instr} {b : List UInt8} (h : encInstr i = .ok b) :
    encInstrs [i] = .ok b := by
  rw [encInstrs_cons_eq, h]
  show Except.ok (b ++ []) = _
  rw [List.append_nil]

theorem EncLe.single {i : Instr} {b : List UInt8} {n : Nat} (h : encInstr i = .ok b)
    (hl : b.length ≤ n) : EncLe [i] n :=
  ⟨b, encInstrs_single h, hl⟩

/-! ## Leaves and operators -/

theorem enc_wide (op : UInt8) (k : Nat) : ([op] ++ encU (Convert.idx k).val).length ≤ 6 := by
  have := idx_encU_le_five k
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem enc_localGet (k : Nat) : EncLe [.localGet ⟨Convert.idx k⟩] 6 :=
  ⟨_, encInstrs_localGet_wide _, enc_wide 0x20 k⟩

theorem enc_localTee (k : Nat) : EncLe [.localTee ⟨Convert.idx k⟩] 6 :=
  .single rfl (enc_wide 0x22 k)

theorem enc_localSet (k : Nat) : EncLe [.localSet ⟨Convert.idx k⟩] 6 :=
  ⟨_, encInstrs_localSet_wide _, enc_wide 0x21 k⟩

theorem enc_call (j : Nat) : EncLe [.call ⟨Convert.idx j⟩] 6 :=
  .single rfl (enc_wide 0x10 j)

theorem enc_intConst (t : IntType) (b : BitVec t.width) : EncLe [.intConst t b] (sConstBound t) :=
  .single rfl (by
    have := encS_toInt_length_le t b
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega)

theorem enc_floatConst (t : FloatType) (b : BitVec t.width) :
    EncLe [.floatConst t b] (fConstBound t) :=
  .single rfl (by
    simp only [List.length_append, List.length_cons, List.length_nil, encFloatBits, encLE_length]
    cases t <;> decide)

theorem enc_intBinOp (t : IntType) (o : IntBinOp) : EncLe [.intBinOp t o] 1 := .single rfl (by simp)

theorem enc_floatBinOp (t : FloatType) (o : FloatBinOp) : EncLe [.floatBinOp t o] 1 :=
  .single rfl (by simp)

theorem enc_intRelOp (t : IntType) (o : IntRelOp) : EncLe [.intRelOp t o] 1 := .single rfl (by simp)

theorem enc_floatRelOp (t : FloatType) (o : FloatRelOp) : EncLe [.floatRelOp t o] 1 :=
  .single rfl (by simp)

theorem enc_eqz (t : IntType) : EncLe [.intTestOp t .eqz] 1 := .single rfl (by simp)

theorem enc_floatUnOp (t : FloatType) (o : FloatUnOp) : EncLe [.floatUnOp t o] 1 :=
  .single rfl (by simp)

theorem enc_select : EncLe [.select none] 1 := .single rfl (by simp)

theorem intUnOpcode_ok (t : IntType) (o : IntUnOp) (h : o.valid t = true) :
    ∃ b, intUnOpcode t o = .ok b := by
  cases t <;> cases o
  all_goals first
    | exact ⟨_, rfl⟩
    | (rename_i s; cases s <;> first
        | exact ⟨_, rfl⟩
        | simp [IntUnOp.valid, PackSize.width, IntType.width] at h)

theorem intUnOpcode_error (t : IntType) (o : IntUnOp) (h : o.valid t = false) :
    ∃ e, intUnOpcode t o = .error e := by
  cases t <;> cases o
  all_goals first
    | (simp [IntUnOp.valid] at h; done)
    | (rename_i s; cases s <;> first
        | exact ⟨_, rfl⟩
        | simp [IntUnOp.valid, PackSize.width, IntType.width] at h)

theorem enc_intUnOp (t : IntType) (o : IntUnOp) (h : o.valid t = true) :
    EncLe [.intUnOp t o] 1 := by
  obtain ⟨b, hb⟩ := intUnOpcode_ok t o h
  refine .single (b := [b]) ?_ (by simp)
  show (intUnOpcode t o >>= fun x => pure [x]) = _
  rw [hb]
  rfl

theorem encConvert_length (c : ConvertOp) : (encConvert c).length = cvtLen c := by
  cases c with
  | wrap | demote | promote => rfl
  | extend s => cases s <;> rfl
  | trunc a b s | truncSat a b s | convert a b s => cases a <;> cases b <;> cases s <;> rfl
  | reinterpretInt a => cases a <;> rfl
  | reinterpretFloat a => cases a <;> rfl

theorem enc_convert (c : ConvertOp) : EncLe [.convert c] (cvtLen c) :=
  .single rfl (encConvert_length c).le

/-! ## Control framing -/

theorem encBlockType_num (t : NumType) : ∃ x, encBlockType (.value (.num t)) = .ok [x] := by
  cases t <;> exact ⟨_, rfl⟩

theorem enc_block (t : NumType) {body : List Instr} {n : Nat} (hb : EncLe body n) :
    EncLe [.block (.value (.num t)) body] (n + 3) := by
  obtain ⟨x, hx⟩ := encBlockType_num t
  obtain ⟨bb, hbb, lb⟩ := hb
  refine .single (b := [0x02] ++ [x] ++ bb ++ [0x0B]) ?_ (by simp; omega)
  simp only [encInstr, hx, hbb, ok_bind, pure_ok]

theorem enc_if (t : NumType) {a b : List Instr} {m n : Nat} (ha : EncLe a m) (hb : EncLe b n) :
    EncLe [.if_ (.value (.num t)) a b] (m + n + 4) := by
  obtain ⟨x, hx⟩ := encBlockType_num t
  obtain ⟨ab, hab, la⟩ := ha
  obtain ⟨bb, hbb, lb⟩ := hb
  by_cases he : b.isEmpty
  · refine .single (b := [0x04] ++ [x] ++ ab ++ [0x0B]) ?_ (by simp; omega)
    simp only [encInstr, hx, hab, hbb, ok_bind, he, ↓reduceIte, pure_ok]
  · refine .single (b := [0x04] ++ [x] ++ ab ++ [0x05] ++ bb ++ [0x0B]) ?_ (by simp; omega)
    simp only [encInstr, hx, hab, hbb, ok_bind, he, Bool.false_eq_true, ↓reduceIte, pure_ok]

/-! ## Trees -/

mutual
theorem xtree_enc : ∀ a : XTree, a.encOk = true → EncLe a.code (xBound a)
  | .local k, _ => enc_localGet k
  | .int t b, _ => enc_intConst t b
  | .flt t b, _ => enc_floatConst t b
  | .tee k a, h => (xtree_enc a h).append (enc_localTee k) (Nat.le_refl _)
  | .bin t o a b, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    exact ((xtree_enc a h.1).append (xtree_enc b h.2) (Nat.le_refl _)).append (enc_intBinOp t o)
      (Nat.le_refl _)
  | .fbin t o a b, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    exact ((xtree_enc a h.1).append (xtree_enc b h.2) (Nat.le_refl _)).append (enc_floatBinOp t o)
      (Nat.le_refl _)
  | .icmp t o a b, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    exact ((xtree_enc a h.1).append (xtree_enc b h.2) (Nat.le_refl _)).append (enc_intRelOp t o)
      (Nat.le_refl _)
  | .fcmp t o a b, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    exact ((xtree_enc a h.1).append (xtree_enc b h.2) (Nat.le_refl _)).append (enc_floatRelOp t o)
      (Nat.le_refl _)
  | .eqz t a, h => (xtree_enc a h).append (enc_eqz t) (Nat.le_refl _)
  | .funop t o a, h => (xtree_enc a h).append (enc_floatUnOp t o) (Nat.le_refl _)
  | .sel a b c, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    exact (((xtree_enc a h.1.1).append (xtree_enc b h.1.2) (Nat.le_refl _)).append
      (xtree_enc c h.2) (Nat.le_refl _)).append enc_select (Nat.le_refl _)
  | .block t e, h => enc_block t (xtree_enc e h)
  | .ite t c a b, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    show EncLe (_ ++ _) (xBound c + xBound a + xBound b + 4)
    exact (xtree_enc c h.1.1).append (enc_if t (xtree_enc a h.1.2) (xtree_enc b h.2))
      (by omega)
  | .call j args, h => (xtrees_enc args h).append (enc_call j) (Nat.le_refl _)
  | .iun t o a, h => by
    simp only [XTree.encOk, Bool.and_eq_true] at h
    exact (xtree_enc a h.2).append (enc_intUnOp t o h.1) (Nat.le_refl _)
  | .cvt c a, h => (xtree_enc a h).append (enc_convert c) (Nat.le_refl _)

theorem xtrees_enc : ∀ as : List XTree, XTree.encOks as = true → EncLe (XTree.codes as) (xBounds as)
  | [], _ => .nil
  | a :: as, h => by
    simp only [XTree.encOks, Bool.and_eq_true] at h
    exact (xtree_enc a h.1).append (xtrees_enc as h.2) (Nat.le_refl _)
end

theorem encInstrs_xtree_bound (a : XTree) (h : a.encOk = true) :
    ∃ bs, encInstrs a.code = .ok bs ∧ bs.length ≤ xBound a :=
  xtree_enc a h

theorem encInstrs_xtrees_bound (as : List XTree) (h : XTree.encOks as = true) :
    ∃ bs, encInstrs (XTree.codes as) = .ok bs ∧ bs.length ≤ xBounds as :=
  xtrees_enc as h

theorem encExpr_xtree_bound (a : XTree) (h : a.encOk = true) :
    ∃ bs, encExpr a.code = .ok bs ∧ bs.length ≤ xBound a + 1 := by
  obtain ⟨bs, hb, lb⟩ := xtree_enc a h
  refine ⟨bs ++ [0x0B], ?_, by simp; omega⟩
  simp only [encExpr, hb, ok_bind, pure_ok]

/-! ## Write statements -/

theorem xset_enc (w : Nat × XTree) (h : w.2.encOk = true) : EncLe (xsetCode w) (xBound w.2 + 6) :=
  (xtree_enc w.2 h).append (enc_localSet w.1) (Nat.le_refl _)

theorem xsets_enc : ∀ ws : List (Nat × XTree), xsetsEncOk ws = true →
    EncLe (ws.flatMap xsetCode) (xsetsBound ws)
  | [], _ => .nil
  | w :: ws, h => by
    simp only [xsetsEncOk, List.all_cons, Bool.and_eq_true] at h
    rw [List.flatMap_cons]
    exact (xset_enc w h.1).append (xsets_enc ws h.2) (by simp [xsetsBound])

theorem encInstrs_xset_bound (w : Nat × XTree) (h : w.2.encOk = true) :
    ∃ bs, encInstrs (xsetCode w) = .ok bs ∧ bs.length ≤ xBound w.2 + 6 :=
  xset_enc w h

theorem encInstrs_xsets_body_bound (ws : List (Nat × XTree)) (body : XTree)
    (hws : xsetsEncOk ws = true) (hb : body.encOk = true) :
    ∃ bs, encInstrs (ws.flatMap xsetCode ++ body.code) = .ok bs ∧
      bs.length ≤ xsetsBound ws + xBound body :=
  (xsets_enc ws hws).append (xtree_enc body hb) (Nat.le_refl _)

/-! ## The guard from typing -/

mutual
theorem encOk_of_ty? (ps : List NumType) (sigs : List NumSig) :
    ∀ (a : XTree) (t : NumType), a.ty? ps sigs = some t → a.encOk = true
  | .local _, _, _ | .int _ _, _, _ | .flt _ _, _, _ => rfl
  | .tee _ a, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next =>
      split at h
      next hp => exact encOk_of_ty? ps sigs a _ hp
      next => cases h
    next => cases h
  | .bin _ _ a b, _, h | .fbin _ _ a b, _, h | .icmp _ _ a b, _, h | .fcmp _ _ a b, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next hp =>
      simp only [XTree.encOk, Bool.and_eq_true]
      exact ⟨encOk_of_ty? ps sigs a _ hp.1, encOk_of_ty? ps sigs b _ hp.2⟩
    next => cases h
  | .eqz _ a, _, h | .funop _ _ a, _, h | .cvt _ a, _, h | .block _ a, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next hp => exact encOk_of_ty? ps sigs a _ hp
    next => cases h
  | .sel a b c, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next ha =>
      split at h
      next hp =>
        simp only [XTree.encOk, Bool.and_eq_true]
        exact ⟨⟨encOk_of_ty? ps sigs a _ ha, encOk_of_ty? ps sigs b _ hp.1⟩,
          encOk_of_ty? ps sigs c _ hp.2⟩
      next => cases h
    next => cases h
  | .ite _ c a b, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next hp =>
      simp only [XTree.encOk, Bool.and_eq_true]
      exact ⟨⟨encOk_of_ty? ps sigs c _ hp.1, encOk_of_ty? ps sigs a _ hp.2.1⟩,
        encOk_of_ty? ps sigs b _ hp.2.2⟩
    next => cases h
  | .call _ args, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next =>
      split at h
      next hp => exact encOks_of_tys? ps sigs args _ hp
      next => cases h
    next => cases h
  | .iun _ _ a, _, h => by
    simp only [XTree.ty?] at h
    split at h
    next hp =>
      simp only [XTree.encOk, Bool.and_eq_true]
      exact ⟨hp.1, encOk_of_ty? ps sigs a _ hp.2⟩
    next => cases h

theorem encOks_of_tys? (ps : List NumType) (sigs : List NumSig) :
    ∀ (as : List XTree) (ts : List NumType), XTree.tys? ps sigs as = some ts →
      XTree.encOks as = true
  | [], _, _ => rfl
  | a :: as, _, h => by
    simp only [XTree.tys?] at h
    split at h
    next ha has =>
      simp only [XTree.encOks, Bool.and_eq_true]
      exact ⟨encOk_of_ty? ps sigs a _ ha, encOks_of_tys? ps sigs as _ has⟩
    next => cases h
end

theorem encOk_of_xsetOk (ps ls : List NumType) (sigs : List NumSig) (w : Nat × XTree)
    (h : xsetOk ps ls sigs w = true) : w.2.encOk = true := by
  simp only [xsetOk] at h
  split at h
  next => exact encOk_of_ty? (ps ++ ls) sigs w.2 _ (beq_iff_eq.mp h)
  next => cases h

/-- A function's code (`XFnL.toB`): its write statements, then its value. -/
theorem encInstrs_xfn_bound (f : XFnL) (hws : xsetsEncOk f.sets = true)
    (hb : f.body.encOk = true) :
    ∃ bs, encInstrs f.toB.code = .ok bs ∧ bs.length ≤ xsetsBound f.sets + xBound f.body :=
  encInstrs_xsets_body_bound f.sets f.body hws hb

/-- Every function of a module that passes `xtypesOkL` meets the guard, so its code encodes. -/
theorem encInstrs_xfn_bound_of_xtypesOkL (fs : List (String × XFnL)) (h : xtypesOkL fs = true)
    (p : String × XFnL) (hp : p ∈ fs) :
    ∃ bs, encInstrs p.2.toB.code = .ok bs ∧
      bs.length ≤ xsetsBound p.2.sets + xBound p.2.body := by
  simp only [xtypesOkL, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hs, hb⟩ := h p hp
  refine encInstrs_xfn_bound p.2 ?_ (encOk_of_ty? _ _ _ _ hb)
  simp only [xsetsEncOk, List.all_eq_true]
  exact fun w hw => encOk_of_xsetOk _ _ _ w (hs w hw)

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.XTreeEncode
