module

public import Silmaril.Dwarf.Location.Defs
import Silmaril.Proofs.Dwarf.Location.Evaluation
import Silmaril.Proofs.Dwarf.Location.Correspondence
import Silmaril.Proofs.Dwarf.Location.Selection

/-! # Verification of DWARF location claims against independent machine states -/

public section

namespace Silmaril.Dwarf.Location

/-- Every byte of a successful little-endian read was present, in bounds and has the indicated digit. -/
theorem load_spec (m : Machine) (addr n x : Nat) (h : m.load addr n = .ok x) :
    x < 256 ^ n ∧ ∀ i < n, addr + i < m.size.modulus ∧
      ∃ b, m.mem (addr + i) = some b ∧ (x / 256 ^ i) % 256 = b.toNat :=
  Proofs.Dwarf.Location.load_spec m addr n x h

/-- Successful evaluation respects the type index, including after a conversion. -/
theorem eval_lt (m : Machine) (fb : Option Nat) {ty : Ty} (e : Expr ty) (x : Nat)
    (h : e.eval m fb = .ok x) : x < (ty.size m.size).modulus :=
  Proofs.Dwarf.Location.eval_lt m fb e x h

/-- Exact local correspondence, with an optional physical layout check. -/
theorem verify_iff (d : Description) (m : Machine) (fb : Option Nat) (e : Expected) :
    verify d m fb e = .ok true ↔ LocalTrue d m fb e :=
  Proofs.Dwarf.Location.verify_iff d m fb e

/-- Accept only when both the frame address and the local observation agree. -/
theorem verifyFrameLocal_iff (frame d : Description) (m : Machine) (base : Nat)
    (e : Expected) :
    verifyFrameLocal frame d m base e = .ok true ↔ FrameLocalTrue frame d m base e :=
  Proofs.Dwarf.Location.verifyFrameLocal_iff frame d m base e

/-- One unavailable part prevents reconstruction, even if every other part is known. -/
theorem hole_unavailable (parts : List Part) (p : Part)
    (hp : p ∈ parts) (hole : p.value = none) : assemble parts = none :=
  Proofs.Dwarf.Location.hole_unavailable parts p hp hole

/-- Verify a spill from the independent frame, allocation and memory facts. -/
theorem frameSlot_true (frame : Description) (m : Machine) (base addr bits x : Nat)
    (offset : Int) (hf : frame.frameBase m = .ok base)
    (hb : base < m.size.modulus) (ha : m.size.wrap ((base : Int) + offset) = addr)
    (hw : 0 < bits ∧ bits ≤ maxBits)
    (hm : m.load addr ((bits + 7) / 8) = .ok x) :
    FrameLocalTrue frame (frameSlot offset) m base
      ⟨bits, x % 2 ^ bits, some [⟨.memory addr, bits, 0⟩]⟩ :=
  Proofs.Dwarf.Location.frameSlot_true frame m base addr bits x offset hf hb ha hw hm

/-- Find all simultaneous locations and apply a default only in gaps. -/
theorem mem_select_iff (ls : Locations) (pc : Nat) (d : Description) :
    d ∈ ls.select pc ↔ ls.Applies pc d :=
  Proofs.Dwarf.Location.mem_select_iff ls pc d

/-- Success requires a valid PC in scope and a nonempty set of truthful copies. -/
theorem verifyAtPC_iff (scope : List Span) (ls : Locations) (m : Machine)
    (fb : Option Nat) (e : Expected) :
    verifyAtPC scope ls m fb e = .ok true ↔ AtPCTrue scope ls m fb e :=
  Proofs.Dwarf.Location.verifyAtPC_iff scope ls m fb e

/-- Jointly check all applicable frame and local descriptions at the same PC. -/
theorem plan_check_iff (p : Plan) (scope : List Span) (m : Machine) (base : Nat)
    (e : Expected) :
    p.check scope m base e = .ok true ↔ p.TrueAt scope m base e :=
  Proofs.Dwarf.Location.plan_check_iff p scope m base e

/-- A pointwise verification rule for a client's reachable-state invariant. -/
theorem corresponds_iff {State : Type} (live : State → Prop) (machine : State → Machine)
    (base : State → Nat) (expected : State → Expected) (scope : List Span) (p : Plan) :
    Corresponds live machine base expected scope p ↔
      ∀ s, live s → p.check scope (machine s) (base s) (expected s) = .ok true := by
  simp only [Corresponds, plan_check_iff]

end Silmaril.Dwarf.Location
