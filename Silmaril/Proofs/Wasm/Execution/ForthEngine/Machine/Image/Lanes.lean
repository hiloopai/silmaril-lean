module

public import Silmaril.Wasm.Execution.ForthEngine.Machine.Image.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Machine.Thms

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs

variable {im : Image} {s : State} {b : Bounds} {i j : Nat}

theorem indexNat (h : i < 2^32) : (index i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem indexLT (h : i < j) (hj : j < 2^32) : index i ≠ index j := by
  intro he
  have := congrArg BitVec.toNat he
  rw [indexNat (by omega), indexNat hj] at this
  omega

theorem indexSucc (n : Nat) : index n + 1 = index (n + 1) :=
  (BitVec.ofNat_add n 1).symm

theorem backIndex (n m : Nat) : index (n + m) - index m = index n := by
  simp only [index, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem lengths (h : Fits b s) :
    s.code.length < 2^32 ∧ s.data.length < 2^32 ∧ s.ret.length < 2^32 :=
  ⟨Nat.lt_of_le_of_lt h.1 b.code.isLt, Nat.lt_of_le_of_lt h.2.1 b.data.isLt,
    Nat.lt_of_le_of_lt h.2.2 b.returns.isLt⟩

theorem repIff : Rep im s ↔ im (.hdr .pc) = s.pc ∧ im (.hdr .sp) = index s.data.length ∧
    im (.hdr .rp) = index s.ret.length ∧ im (.hdr .len) = index s.code.length ∧
    CodeAt im s.code ∧ StackAt im .data s.data ∧ StackAt im .ret s.ret := by
  constructor
  · intro h
    exact ⟨h.pc, h.sp, h.rp, h.len, h.code, h.data, h.ret⟩
  · rintro ⟨a,b,c,d,e,f,g⟩
    exact ⟨a,b,c,d,e,f,g⟩

theorem codeHdr (c : List InstrPair) (k : Header) (v : Cell) :
    CodeAt (im.put (.hdr k) v) c ↔ CodeAt im c := by
  simp [CodeAt]

theorem codeSlot (c : List InstrPair) (l : Lane) (x v : Cell) (ho : l ≠ .op) (hi : l ≠ .imm) :
    CodeAt (im.put (.slot l x) v) c ↔ CodeAt im c := by
  simp [CodeAt, Ne.symm ho, Ne.symm hi]

theorem stackHdr (xs : List Cell) (l : Lane) (k : Header) (v : Cell) :
    StackAt (im.put (.hdr k) v) l xs ↔ StackAt im l xs := by
  induction xs <;> simp [StackAt, *]

theorem stackOther (xs : List Cell) (l m : Lane) (x v : Cell) (h : l ≠ m) :
    StackAt (im.put (.slot m x) v) l xs ↔ StackAt im l xs := by
  induction xs <;> simp [StackAt, *]

theorem stackAbove (xs : List Cell) (l : Lane) (v : Cell)
    (hle : xs.length ≤ i) (hi : i < 2^32) :
    StackAt (im.put (.slot l (index i)) v) l xs ↔ StackAt im l xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have lt : xs.length < i := hle
    simp [StackAt, ih lt.le, indexLT lt hi]

theorem codeAppend {c : List InstrPair} (hc : CodeAt im c)
    (h : c.length < 2^32) (w : InstrPair) :
    CodeAt ((im.put (.slot .op (index c.length)) w.1).put (.slot .imm (index c.length)) w.2)
      (c ++ [w]) := by
  intro i hi
  by_cases lt : i < c.length
  · simpa [List.getElem_append_left lt, indexLT lt h] using hc i lt
  · have : i = c.length := by simp only [List.length_append, List.length_singleton] at hi; omega
    subst i
    simp

theorem stackRead {xs : List Cell} {l : Lane} (h : StackAt im l xs) (hi : i < xs.length) :
    im (.slot l (index (xs.length - 1 - i))) = xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      rw [show (x :: xs).length - 1 - (i + 1) = xs.length - 1 - i by simp; omega]
      exact ih h.2 hi'

private theorem stackUnique {xs ys : List Cell} {l : Lane} (h : StackAt im l xs)
    (h' : StackAt im l ys) (len : xs.length = ys.length) : xs = ys := by
  apply List.ext_getElem len
  intro i a b
  rw [← stackRead h a, ← stackRead h' b, len]

theorem unique {t : State} {c : Bounds} (h : Rep im s) (g : Rep im t)
    (hf : Fits b s) (hg : Fits c t) : s = t := by
  have ⟨hs, hd, hr⟩ := lengths hf
  have ⟨ht, hd', hr'⟩ := lengths hg
  have len {i j : Nat} (hi : i < 2^32) (hj : j < 2^32) (heq : index i = index j) : i = j :=
    (indexNat hi).symm.trans ((congrArg BitVec.toNat heq).trans (indexNat hj))
  have code : s.code = t.code := List.ext_getElem (len hs ht (h.len.symm.trans g.len))
    (fun i a b => (h.code i a).symm.trans (g.code i b))
  have data := stackUnique h.data g.data (len hd hd' (h.sp.symm.trans g.sp))
  have ret := stackUnique h.ret g.ret (len hr hr' (h.rp.symm.trans g.rp))
  have pc := h.pc.symm.trans g.pc
  cases s; cases t; cases code; cases data; cases ret; cases pc; rfl

end Silmaril.Wasm.Execution.ForthEngine.Machine.Proofs
