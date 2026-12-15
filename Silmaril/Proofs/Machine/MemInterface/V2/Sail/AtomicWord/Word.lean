module

public import Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Proofs

open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord)

private theorem join_bytes (w : Word) :
    w.extractLsb' 24 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 0 8 = w := by
  simp [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']

private theorem split_word (b₀ b₁ b₂ b₃ : Byte) :
    bytes (b₃ ++ b₂ ++ b₁ ++ b₀) = [b₀, b₁, b₂, b₃] := by
  simp [bytes, BitVec.extractLsb'_append_eq_ite (xlo := b₀) (xhi := b₃ ++ b₂ ++ b₁),
    BitVec.extractLsb'_append_eq_ite (xlo := b₁) (xhi := b₃ ++ b₂),
    BitVec.extractLsb'_append_eq_ite (xlo := b₂) (xhi := b₃)]

private theorem codec (b₀ b₁ b₂ b₃ : Byte) (w : Word) :
    b₃ ++ b₂ ++ b₁ ++ b₀ = w ↔ [b₀, b₁, b₂, b₃] = bytes w := by
  constructor
  · rintro rfl
    exact (split_word ..).symm
  · simp only [bytes, List.cons.injEq, and_true]
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact join_bytes w

theorem read_iff (m : Mem) (a : Addr) (w : Word) :
    readWord m a = some w ↔ readMem m a.val 4 = some (bytes w) := by
  unfold readWord
  simp only [readMem, Nat.add_assoc, Nat.reduceAdd]
  cases m a.val <;> simp
  cases m (a.val + 1) <;> simp
  cases m (a.val + 2) <;> simp
  cases m (a.val + 3) <;> simp [codec]

theorem read_put (m : Mem) (a : Addr) (w : Word) : readWord (put m a w) a = some w := by
  rw [read_iff]
  simp [put, readMem, writeMem, entryByte, bytes, Nat.add_assoc]

theorem put_frame (m : Mem) (a : Addr) (w : Word) (x : Nat) (h : x < a.val ∨ a.val + 4 ≤ x) :
    put m a w x = m x := by
  unfold put writeMem entryByte
  split
  · rw [List.getElem?_eq_none (by change 4 ≤ x - a.val; omega)]
    rfl
  · rfl

theorem put_back {m : Mem} {a : Addr} {w : Word} (h : readWord m a = some w) :
    put m a w = m := by
  funext x
  by_cases hx : x < a.val ∨ a.val + 4 ≤ x
  · exact put_frame m a w x hx
  have hr := (read_iff m a w).mp h
  simp only [readMem, Nat.add_assoc, Nat.reduceAdd] at hr
  cases h₀ : m a.val <;> cases h₁ : m (a.val + 1) <;>
    cases h₂ : m (a.val + 2) <;> cases h₃ : m (a.val + 3) <;>
    simp [h₀, h₁, h₂, h₃] at hr
  obtain rfl | rfl | rfl | rfl : x = a.val ∨ x = a.val + 1 ∨ x = a.val + 2 ∨ x = a.val + 3 := by
    omega
  all_goals simp [put, writeMem, entryByte, ← hr, h₀, h₁, h₂, h₃]

end Silmaril.Machine.MemInterface.V2.Sail.AtomicWord.Proofs
