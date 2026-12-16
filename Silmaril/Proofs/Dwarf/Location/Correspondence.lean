module

public import Silmaril.Dwarf.Location.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location

open Silmaril.Dwarf.Location

theorem verify_iff (d : Description) (m : Machine) (fb : Option Nat) (e : Expected) :
    verify d m fb e = .ok true ↔ LocalTrue d m fb e := by
  unfold verify LocalTrue
  cases d.read m fb e.bits <;> simp [bind, Except.bind, pure, Except.pure]

theorem verifyFrameLocal_iff (frame d : Description) (m : Machine) (base : Nat)
    (e : Expected) :
    verifyFrameLocal frame d m base e = .ok true ↔ FrameLocalTrue frame d m base e := by
  unfold verifyFrameLocal FrameLocalTrue
  cases frame.frameBase m with
  | error f => simp [bind, Except.bind]
  | ok a =>
    by_cases h : a = base <;> simp [bind, Except.bind, pure, Except.pure, h, verify_iff]

theorem hole_unavailable (parts : List Part) (p : Part)
    (hp : p ∈ parts) (hole : p.value = none) : assemble parts = none := by
  induction parts with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with eq | mem
    · simp [assemble, ← eq, hole]
    · cases hv : q.value <;> simp [assemble, hv, ih mem]

theorem frameSlot_true (frame : Description) (m : Machine) (base addr bits x : Nat)
    (offset : Int) (hf : frame.frameBase m = .ok base)
    (hb : base < m.size.modulus) (ha : m.size.wrap ((base : Int) + offset) = addr)
    (hw : 0 < bits ∧ bits ≤ maxBits)
    (hm : m.load addr ((bits + 7) / 8) = .ok x) :
    FrameLocalTrue frame (frameSlot offset) m base
      ⟨bits, x % 2 ^ bits, some [⟨.memory addr, bits, 0⟩]⟩ := by
  refine ⟨hf, [⟨⟨.memory addr, bits, 0⟩, some (x % 2 ^ bits)⟩], ?_, ?_⟩
  · have nz := Nat.ne_of_gt hw.1
    have ok := Nat.not_lt.mpr hw.2
    simp [frameSlot, Description.read, Piece.read, Expr.eval, require, Machine.address,
      nz, ok, hb, ha, hm, bind, Except.bind, pure, Except.pure]
  · simp [Expected.Matches, assemble]

end Silmaril.Proofs.Dwarf.Location
