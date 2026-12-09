module

public import Silmaril.Machine.BPF.Translation.Block

@[expose] public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation
open Silmaril.Machine.BPF.Extended

variable {σ : Type}

theorem addr_eq (k : ISA.Imm) (hk : k.toNat < 16) :
    (addr k).toNat = 2^32 + 512 - 4 * (k.toNat + 1) := by
  simp [addr, framePointer, frameBase, frameSize, scratchOffset, BitVec.toNat_add,
    BitVec.toNat_signExtend, BitVec.toNat_neg, BitVec.msb_eq_decide]
  split <;> omega

theorem scratch_initial (w : World σ) (ctx : Word) (o : ISA.Endian) :
    ScratchMatches o (initial w ctx).world.memory (fun _ => none) := by
  intro k hk i hi
  have ha := addr_eq k hk
  simp only [initial, Memory.frame, Memory.replace, frameBase, frameSize]
  rw [ite_eq_left (by omega)]

theorem span_ok (aligned : Bool) (k : ISA.Imm) (hk : k.toNat < 16) :
    checkSpan aligned .w (addr k) = .ok () := by
  have ha := addr_eq k hk
  have h₁ : (addr k).toNat + 4 ≤ 2^64 := by omega
  have h₂ : (addr k).toNat % 4 = 0 := by omega
  simp [checkSpan, bytes, h₂, show ¬ (addr k).toNat + 4 > 2^64 from by omega]
  rfl

theorem scratch_store {o : ISA.Endian} {m : Memory} {s : Classic.State}
    (h : ScratchMatches o m s.mem) (aligned : Bool) (k v : ISA.Imm) (hk : k.toNat < 16) :
    ∃ m', m.store o aligned .w (addr k) (widen v) = .ok m' ∧
      ScratchMatches o m' (s.store k v).mem := by
  have hw : (List.range 4).all (fun i => (m ((addr k).toNat + i)).writable) := by
    apply List.all_eq_true.mpr
    intro i hi
    rw [h k hk i (List.mem_range.mp hi)]
    cases s.mem k <;> rfl
  refine ⟨m.replace (addr k).toNat 4 (fun i => .rw (byteAt (widen v) (lane o 4 i))), ?_, ?_⟩
  · simp [Memory.store, span_ok aligned k hk, hw, bytes]
    rfl
  · intro j hj i hi
    by_cases he : j = k
    · subst j
      simp [Memory.replace, Classic.State.store, hi]
    · have hn : j.toNat ≠ k.toNat := fun e => he (BitVec.eq_of_toNat_eq e)
      have aj := addr_eq j hj
      have ak := addr_eq k hk
      simp only [Classic.State.store, he, ↓reduceIte, Memory.replace]
      rw [ite_eq_right (by omega)]
      exact h j hj i hi

private theorem pack (v : ISA.Imm) (o : ISA.Endian) :
    readWord o 4 (fun i => some (byteAt (widen v) (lane o 4 i))) = some (widen v) := by
  cases o <;>
    simp [readWord, show List.range 4 = [0,1,2,3] from rfl, byteAt, lane, widen]
  all_goals
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth]
    grind

theorem scratch_load {o : ISA.Endian} {m : Memory} {c : Classic.Scratch}
    (h : ScratchMatches o m c) (aligned : Bool) (k v : ISA.Imm) (hk : k.toNat < 16)
    (hv : c k = some v) : m.load o aligned .w (addr k) = .ok (widen v) := by
  have hr : readWord o 4 (fun i => (m ((addr k).toNat + i)).byte?) = some (widen v) := by
    rw [← pack v o]
    simp [readWord, show List.range 4 = [0,1,2,3] from rfl,
      h k hk 0 (by decide), h k hk 1 (by decide), h k hk 2 (by decide),
      h k hk 3 (by decide), hv, Cell.byte?, -Nat.add_zero]
  simp only [Memory.load, span_ok aligned k hk, bytes, hr]
  rfl

end Silmaril.Proofs.Machine.BPF.Translation
