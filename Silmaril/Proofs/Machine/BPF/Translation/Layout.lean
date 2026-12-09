module

public import Silmaril.Machine.BPF.Translation.Compiler

public section
namespace Silmaril.Proofs.Machine.BPF.Translation
open Silmaril.Machine.BPF Silmaril.Machine.BPF.Translation

theorem lower_length (d : Nat → Nat) (i : ISA.Classic.Insn) :
    0 < (lower d i).length ∧ (lower d i).length ≤ 6 := by
  cases i <;> simp [lower]
  split <;> simp

theorem span_bound (p : List ISA.Classic.Insn) (n : Nat) :
    span (blocks p) n ≤ 6 * p.length := by
  induction p generalizing n with
  | nil => simp [blocks, span]
  | cons i is ih =>
    cases n with
    | zero => simp [span]
    | succ n =>
      have h := lower_length (span (blocks is)) i
      specialize ih n
      simp only [span, blocks, List.take_succ_cons, List.map_cons, List.sum_cons,
        List.length_cons] at *
      omega

theorem offset (p : List ISA.Classic.Insn) (h : p.length ≤ 4096) (n b : Nat) (hb : b ≤ 1) :
    (BitVec.ofNat 16 (span (blocks p) n + b)).toInt = ↑(span (blocks p) n + b) := by
  have := span_bound p n
  rw [BitVec.toInt_ofNat']
  simp only [Int.bmod]
  omega

theorem blocks_drop (p : List ISA.Classic.Insn) (n : Nat) :
    (blocks p).drop n = blocks (p.drop n) := by
  induction p generalizing n with
  | nil => simp [blocks]
  | cons i is ih => cases n <;> simp [blocks, ih]

theorem label_add (p : List ISA.Classic.Insn) (m n : Nat) :
    label p (m + n) = label p m + span (blocks (p.drop m)) n := by
  simp [label, span, List.take_add, blocks_drop, Nat.add_assoc]

theorem label_step {p : List ISA.Classic.Insn} {pc : Nat} {i : ISA.Classic.Insn}
    (hi : p[pc]? = some i) (n : Nat) :
    let d := span (blocks (p.drop (pc + 1)))
    label p (pc + 1 + n) = label p pc + (lower d i).length + d n := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  rw [label_add, label_add, List.drop_eq_getElem_cons h]
  simp [blocks, span]

theorem emit_split {p : List ISA.Classic.Insn} {pc : Nat} {i : ISA.Classic.Insn}
    (hi : p[pc]? = some i) :
    let pre := prologue ++ ((blocks p).take pc).flatten
    let tail := blocks (p.drop (pc + 1))
    pre.length = label p pc ∧
      prologue ++ (blocks p).flatten = pre ++ lower (span tail) i ++ tail.flatten := by
  obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp hi
  constructor
  · simp [label, span]
  · conv => lhs; rw [← List.take_append_drop pc (blocks p), blocks_drop, List.drop_eq_getElem_cons h]
    simp [blocks]

end Silmaril.Proofs.Machine.BPF.Translation
