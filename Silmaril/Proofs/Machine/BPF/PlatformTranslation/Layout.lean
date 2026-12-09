module

public import Silmaril.Machine.BPF.PlatformTranslation.Defs
import Silmaril.Machine.BPF.Translation.Thms

public section
namespace Silmaril.Proofs.Machine.BPF.PlatformTranslation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.PlatformTranslation

theorem core_lower (pc : Nat) (d : Nat → Nat) (i : ISA.Classic.Insn)
    (h : Translation.usesPacket i = false) :
    lower pc d i = (Translation.lower d i).map .core := by
  cases i <;> first | rfl | contradiction

theorem lower_length (pc : Nat) (d : Nat → Nat) (i : ISA.Classic.Insn) :
    0 < (lower pc d i).length ∧ (lower pc d i).length ≤ 8 := by
  cases hp : Translation.usesPacket i
  · rw [core_lower _ _ _ hp, List.length_map]
    have := Silmaril.Machine.BPF.Translation.lower_length d i
    omega
  · cases i <;> simp [Translation.usesPacket] at hp <;> simp [lower]

theorem span_bound (pc : Nat) (p : List ISA.Classic.Insn) (n : Nat) :
    span (blocks pc p) n ≤ 8 * p.length := by
  induction p generalizing n pc with
  | nil => simp [blocks, span]
  | cons i is ih =>
    cases n with
    | zero => simp [span]
    | succ n =>
      have h := lower_length pc (span (blocks (pc + 1) is)) i
      specialize ih (pc + 1) n
      simp only [span, blocks, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.length_cons] at *
      omega

/-- The current instruction is excluded, so the suffix has at most 4095 entries. -/
theorem offset (pc : Nat) (p : List ISA.Classic.Insn) (h : p.length < 4096)
    (n b : Nat) (hb : b ≤ 1) :
    (BitVec.ofNat 16 (span (blocks pc p) n + b)).toInt = ↑(span (blocks pc p) n + b) := by
  have := span_bound pc p n
  rw [BitVec.toInt_ofNat']
  simp only [Int.bmod]
  omega

theorem blocks_drop (p : List ISA.Classic.Insn) (pc n : Nat) :
    (blocks pc p).drop n = blocks (pc + n) (p.drop n) := by
  induction p generalizing n pc with
  | nil => simp [blocks]
  | cons i is ih => cases n <;> simp [blocks, ih, Nat.add_assoc, Nat.add_comm 1]

theorem label_add (p : List ISA.Classic.Insn) (m n : Nat) :
    label p (m + n) = label p m + span (blocks m (p.drop m)) n := by
  simp [label, span, List.take_add, blocks_drop, Nat.add_assoc]

theorem label_step {p : List ISA.Classic.Insn} {pc : Nat} {i : ISA.Classic.Insn}
    (hi : p[pc]? = some i) (n : Nat) :
    let d := span (blocks (pc + 1) (p.drop (pc + 1)))
    label p (pc + 1 + n) = label p pc + (lower pc d i).length + d n := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [label_add, label_add, List.drop_eq_getElem_cons h]
  simp [blocks, span]

theorem emit_split {p : List ISA.Classic.Insn} {pc : Nat} {i : ISA.Classic.Insn}
    (hi : p[pc]? = some i) :
    let pre := prologue ++ ((blocks 0 p).take pc).flatten
    let tail := blocks (pc + 1) (p.drop (pc + 1))
    pre.length = label p pc ∧ emit p = pre ++ lower pc (span tail) i ++ tail.flatten := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  constructor
  · simp [label, span]
  · unfold emit
    conv => lhs; rw [← List.take_append_drop pc (blocks 0 p), blocks_drop, List.drop_eq_getElem_cons h]
    simp [blocks]

end Silmaril.Proofs.Machine.BPF.PlatformTranslation
