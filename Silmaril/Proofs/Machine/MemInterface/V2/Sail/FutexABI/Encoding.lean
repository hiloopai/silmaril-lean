module

public import Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Defs

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs

open Futex (Addr)
open Silmaril.X86.MemoryModel.Tso (Mem readMem)

theorem decode_iff (mode : Mode) (nr : Nat) (xs : List Reg) (r : Request) :
    decode mode nr xs = some r ↔ nr = nrFutex ∧
      ∃ ptr rest, xs = ptr :: opcode mode r.op :: r.val :: rest ∧
        ptr.toNat = r.addr.val ∧
        (match r.op with
          | .wait => rest.head? = some 0
          | .wake => 0 < r.val.toNat ∧ r.val.toNat < 2^31) := by
  constructor
  · intro h
    unfold decode at h
    split at h
    next ptr code val rest =>
      split at h
      next ok =>
        dsimp only at h
        split at h
        next hw =>
          cases Option.some.inj h
          exact ⟨ok.1, ptr, rest, by rw [hw.1], rfl, hw.2⟩
        next =>
          split at h
          next hw =>
            cases Option.some.inj h
            exact ⟨ok.1, ptr, rest, by rw [hw.1], rfl, hw.2⟩
          next => contradiction
      next => contradiction
    next => contradiction
  · rintro ⟨rfl, ptr, rest, rfl, ha, hv⟩
    obtain ⟨op, ⟨a, hal, hfit⟩, val⟩ := r
    change ptr.toNat = a at ha
    subst a
    have hd : opcode mode .wake ≠ opcode mode .wait := by cases mode <;> decide
    cases op <;> dsimp at hv <;> simp [decode, hal, hfit, hv, hd]

private theorem pack_iff (b₀ b₁ b₂ b₃ : BitVec 8) (v : Reg) :
    [b₀, b₁, b₂, b₃] = lowBytes v ↔ b₃ ++ b₂ ++ b₁ ++ b₀ = v.setWidth 32 := by
  change [b₀, b₁, b₂, b₃] =
    [(v >>> 0).setWidth 8, (v >>> 8).setWidth 8, (v >>> 16).setWidth 8,
      (v >>> 24).setWidth 8] ↔ _
  simp only [BitVec.setWidth_ushiftRight_eq_extractLsb, List.cons.injEq, and_true]
  constructor
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    simp [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb']
    rw [← BitVec.setWidth_ushiftRight_eq_extractLsb]; simp
  · intro h
    have pick (offset : Nat) (ht : offset + 8 ≤ 32) :
        (b₃ ++ b₂ ++ b₁ ++ b₀).extractLsb' offset 8 = v.extractLsb' offset 8 := by
      rw [h, BitVec.extractLsb'_setWidth_of_le ht]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      rw [← pick _ (by decide)] <;>
      simp (config := { index := false })
        [BitVec.extractLsb'_append_eq_of_add_le, BitVec.extractLsb'_append_eq_of_le]

theorem matches_iff (m : Mem) (a : Addr) (v : Reg) :
    readMem m a.val 4 = some (lowBytes v) ↔ Futex.readWord m a = some (v.setWidth 32) := by
  simp only [readMem, Futex.readWord, Nat.add_assoc, Nat.reduceAdd]
  cases m a.val <;> cases m (a.val + 1) <;> cases m (a.val + 2) <;>
    cases m (a.val + 3) <;> simp [pack_iff]

theorem missing_iff (m : Mem) (a : Addr) :
    readMem m a.val 4 = none ↔ Futex.readWord m a = none := by
  simp only [readMem, Futex.readWord, Nat.add_assoc, Nat.reduceAdd]
  cases m a.val <;> cases m (a.val + 1) <;> cases m (a.val + 2) <;>
    cases m (a.val + 3) <;> simp

end Silmaril.Machine.MemInterface.V2.Sail.FutexABI.Proofs
