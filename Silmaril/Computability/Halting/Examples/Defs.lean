module

public import Silmaril.Computability.Halting.Defs

@[expose] public section

namespace Silmaril.Computability.Halting.Examples

open Nat.Partrec (Code)

def encodedZero := numericPoint (Code.encodeCode .zero) 0

def codeZero := codePoint .zero 0

def skiZero := skiPoint (codeToSKI .zero 0)

def loop := urmPoint [.J 0 0 0] []

def twoSuccessors := codePoint (.comp .succ .succ) 0

/-- The typed transition table for the BB(2) fixture `1RB1LB_1LA1RZ`.
The final cell has a halt target outside the two-state table. -/
def busyBeaverTwo : BusyBeaver.Program :=
  ⟨1, 1, ⟨fun state symbol =>
    match state.val, symbol.val with
    | 0, 0 => some ⟨1, .right, 1⟩
    | 0, _ => some ⟨1, .left, 1⟩
    | _, 0 => some ⟨1, .left, 0⟩
    | _, _ => none⟩⟩

def busyBeaverTwoPoint := busyBeaverPoint busyBeaverTwo

end Silmaril.Computability.Halting.Examples
