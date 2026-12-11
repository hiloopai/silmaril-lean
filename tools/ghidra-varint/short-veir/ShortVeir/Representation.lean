module

public import ShortVeir.Plans
public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
import all Veir.Interpreter.Memory

@[expose] public section
namespace ShortVeir
open Veir Silmaril.Machine.Ghidra.Varint

abbrev Bytes := Array (Option UInt8)

def dataCell : Option UInt8 → MemoryByte
  | none => .poisoned
  | some a => ⟨a,0⟩

def flagCell : Option UInt8 → MemoryByte
  | none => ⟨0,0⟩
  | some _ => ⟨255,0⟩

def Agrees (xs : Bytes) (m : MemoryState) (i : Nat) :=
  m.byte (65536 + i.toUInt64) = dataCell xs[i]?.join ∧
  m.byte (65632 + i.toUInt64) = flagCell xs[i]?.join

/-- The first 80 bytes live in two concrete native objects. The caller
retains the suffix of larger arrays and the event prefix across calls. -/
def Represents (xs : Bytes) (m : MemoryState) :=
  80 ≤ xs.size ∧ m.objects = objects ∧ ∀ i, i < 80 → Agrees xs m i

def Suffix (xs ys : Bytes) := xs.size = ys.size ∧ ∀ i, 80 ≤ i → xs[i]? = ys[i]?

def write (xs : Bytes) (p n v : Nat) :=
  (List.range n).foldl (fun acc i => acc.setIfInBounds (p+i) (some (v / 256^i).toUInt8)) xs

theorem Represents.read (h : Represents xs m) (hi : i < 80) (ha : xs[i]? = some (some a)) :
    present m i a := by
  simpa [Agrees, present, ha, dataCell, flagCell] using h.2.2 i hi

private theorem patch_byte (m : MemoryState) (p q : UInt64) (v : MemoryByte) :
    (patch m p v).byte q = if p = q then v else m.byte q := by
  simp [MemoryState.byte, patch, Std.ExtHashMap.getD_insert]

private theorem separate {i j : Nat} (hi : i < 80) (hj : j < 80) :
    65536 + i.toUInt64 ≠ 65632 + j.toUInt64 := by
  intro h
  have e := congrArg UInt64.toNat h
  simp [UInt64.toNat_add] at e
  omega

private theorem offset {i j : Nat} (hi : i < 80) (hj : j < 80) (q : UInt64) :
    q + i.toUInt64 = q + j.toUInt64 ↔ i = j := by
  constructor
  · intro h
    have e := congrArg UInt64.toNat h
    simp [UInt64.toNat_add] at e
    omega
  · intro e; rw [e]

private theorem plus (q : UInt64) (p i : Nat) :
    q + p.toUInt64 + i.toUInt64 = q + (p+i).toUInt64 := by
  simp [UInt64.ofNat_add, UInt64.add_assoc]

private theorem encodePrefix (xs : Bytes) (k : Nat) (hk : k ≤ 80) :
    ∃ m : MemoryState, m.objects = objects ∧ ∀ i, i < k → Agrees xs m i := by
  induction k with
  | zero => exact ⟨{MemoryState.empty with objects}, rfl, by omega⟩
  | succ k ih =>
    obtain ⟨m,obj,ok⟩ := ih (by omega)
    let d := patch m (65536+k.toUInt64) (dataCell xs[k]?.join)
    let t := patch d (65632+k.toUInt64) (flagCell xs[k]?.join)
    refine ⟨t, obj, fun i hi => ?_⟩
    have a : k < 80 := by omega
    have b : i < 80 := by omega
    simp only [Agrees, t, d, patch_byte, separate a b, Ne.symm (separate b a),
      offset a b, ↓reduceIte]
    by_cases same : k = i
    · simp [same]
    · simp only [same, ↓reduceIte]
      exact ok i (by omega)

theorem representable (xs : Bytes) (h : 80 ≤ xs.size) : ∃ m, Represents xs m := by
  obtain ⟨m,hm⟩ := encodePrefix xs 80 (by decide)
  exact ⟨m, h, hm⟩

theorem Represents.unique (h : Represents xs m) (k : Represents ys m) (tail : Suffix xs ys) :
    xs = ys := by
  apply Array.ext_getElem?
  intro i
  by_cases hi : i < 80
  · have hx := h.1
    have hy := k.1
    have eq := (h.2.2 i hi).1.symm.trans (k.2.2 i hi).1
    simp only [Array.getElem?_eq_getElem (show i < xs.size by omega),
      Array.getElem?_eq_getElem (show i < ys.size by omega), Option.join_some] at eq ⊢
    cases he : xs[i] <;> cases hf : ys[i] <;>
      simp_all [dataCell, MemoryByte.poisoned]
  · exact tail.2 i (by omega)

private theorem paint_succ :
    paint m q (n+1) v = patch (paint m q n v) (q+n.toUInt64) (cell (v/256^n)) := by
  simp [paint, List.range_succ]

theorem paint_frame (h : ∀ i, i < n → q+i.toUInt64 ≠ a) :
    (paint m q n v).byte a = m.byte a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [paint_succ, patch_byte, ite_eq_right (h n (by omega))]
    exact ih (fun i hi => h i (by omega))

theorem paint_objects : (paint m p n v).objects = m.objects := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paint_succ]; exact ih

private theorem paint_at (h : p+n ≤ 80) (hi : i < 80) (m : MemoryState) (q : UInt64) :
    (paint m (q+p.toUInt64) n v).byte (q+i.toUInt64) =
      if p ≤ i ∧ i < p+n then cell (v / 256^(i-p)) else m.byte (q+i.toUInt64) := by
  induction n with
  | zero => simp [paint]; omega
  | succ n ih =>
    rw [paint_succ, patch_byte, plus, ih (by omega)]
    simp only [offset (show p+n < 80 by omega) hi]
    by_cases e : p+n = i
    · subst i; simp
    · simp only [e, ↓reduceIte]
      split <;> split <;> first | rfl | omega

private theorem write_succ :
    write xs p (n+1) v = (write xs p n v).setIfInBounds (p+n) (some (v/256^n).toUInt8) := by
  simp [write, List.range_succ]

theorem write_size : (write xs p n v).size = xs.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [write_succ, Array.size_setIfInBounds, ih]

private theorem write_at (h : p+n ≤ xs.size) :
    (write xs p n v)[i]? =
      if p ≤ i ∧ i < p+n then some (some (v/256^(i-p)).toUInt8) else xs[i]? := by
  induction n with
  | zero => simp [write]; omega
  | succ n ih =>
    rw [write_succ, Array.getElem?_setIfInBounds, write_size, ih (by omega)]
    by_cases e : p+n = i
    · subst i; simp [show p+n < xs.size by omega]
    · simp only [e, ↓reduceIte]
      split <;> split <;> first | rfl | omega

private theorem mark (hn : n = 1 ∨ n = 8) (hi : i < n) :
    ((256^n - 1) / 256^i).toUInt8 = 255 := by
  rcases hn with rfl | rfl
  · have : i = 0 := by omega
    subst i; rfl
  · exact (show ∀ j : Fin 8, (((256 : Nat)^8 - 1) / 256^j.val).toUInt8 = (255 : UInt8) by decide) ⟨i, hi⟩

theorem Represents.save (r : Represents xs m) (h : p+n ≤ 80) (hn : n = 1 ∨ n = 8) :
    Represents (write xs p n v) (ShortVeir.save m p n v) ∧ Suffix xs (write xs p n v) := by
  have room := Nat.le_trans h r.1
  refine ⟨⟨by rw [write_size]; exact r.1, by simp [ShortVeir.save, paint_objects, r.2.1], ?_⟩,
    write_size.symm, ?_⟩
  · intro i hi
    have cross : ∀ j, j < n → 65632 + p.toUInt64 + j.toUInt64 ≠ 65536+i.toUInt64 := by
      intro j hj; rw [plus]; exact Ne.symm (separate hi (by omega))
    have back : ∀ j, j < n → 65536 + p.toUInt64 + j.toUInt64 ≠ 65632+i.toUInt64 := by
      intro j hj; rw [plus]; exact separate (by omega) hi
    unfold Agrees ShortVeir.save
    rw [paint_frame cross, paint_at h hi, paint_at h hi, paint_frame back, write_at room]
    by_cases inside : p ≤ i ∧ i < p+n
    · simp only [inside, cell, dataCell, flagCell,
        mark hn (show i-p < n by omega)]
      exact ⟨rfl,rfl⟩
    · simp only [inside, ↓reduceIte]
      exact r.2.2 i hi
  · intro i hi
    rw [write_at room, ite_eq_right (by omega)]

end ShortVeir
