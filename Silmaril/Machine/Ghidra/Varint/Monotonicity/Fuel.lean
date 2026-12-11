module

public import Silmaril.Machine.Ghidra.Varint.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Defs

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Monotonicity

/-- One attempted IMARK, with a successor configuration or a terminal result. -/
abbrev Tick (S R : Type) := Sum S R
abbrev History (S R : Type) := List (S × Tick S R) × Option R

/-- Record the input and the actual step, including a terminal fault.
An absent result means the budget ran out. -/
def scan {S R : Type} (step : S → Tick S R) : Nat → S → History S R
  | 0, _ => ([], none)
  | fuel + 1, s =>
    match step s with
    | .inl t =>
      let rest := scan step fuel t
      ((s, .inl t) :: rest.1, rest.2)
    | .inr y => ([(s, .inr y)], some y)

def lengthStep (s : Nat × Regs) : Tick (Nat × Regs) (Except Fault Regs) :=
  match code.find? (·.pc == s.1) with
  | none => .inr (.error .badPC)
  | some i =>
    match i.step s.2 with
    | .ok (.next pc r) => .inl (pc, r)
    | .ok (.done r) => .inr (.ok r)
    | .error e => .inr (.error e)

abbrev Config := Nat × Codec.Regs × Codec.State

def codecStep (l : Codec.Layout) (s : Config) :
    Tick Config (Except Codec.Fault (Codec.Regs × Codec.State)) :=
  match Codec.code.find? (·.pc == s.1) with
  | none => .inr (.error .badPC)
  | some i =>
    match i.step l s.2.1 s.2.2 with
    | .ok (.next pc r t) => .inl (pc, r, t)
    | .ok (.done r t) => .inr (.ok (r, t))
    | .error e => .inr (.error e)

end Silmaril.Machine.Ghidra.Varint.Monotonicity
