module

public import Silmaril.Computability.BusyBeaver.Notation

@[expose] public section

namespace Silmaril.Computability.CollatzTM

open BusyBeaver

/-- State indices are the rows `A` through `T` of the Busy Beaver notation. -/
abbrev State := Fin 20

namespace State
@[match_pattern] abbrev start : State := 0
@[match_pattern] abbrev first : State := 1
@[match_pattern] abbrev second : State := 2
@[match_pattern] abbrev scanEven : State := 3
@[match_pattern] abbrev scanOdd : State := 4
@[match_pattern] abbrev eraseEvenFirst : State := 5
@[match_pattern] abbrev eraseEvenSecond : State := 6
@[match_pattern] abbrev crossEvenInput : State := 7
@[match_pattern] abbrev appendEven : State := 8
@[match_pattern] abbrev returnEvenOutput : State := 9
@[match_pattern] abbrev returnEvenInput : State := 10
@[match_pattern] abbrev eraseOdd : State := 11
@[match_pattern] abbrev crossOddInput : State := 12
@[match_pattern] abbrev appendOddFirst : State := 13
@[match_pattern] abbrev appendOddSecond : State := 14
@[match_pattern] abbrev appendOddThird : State := 15
@[match_pattern] abbrev returnOddOutput : State := 16
@[match_pattern] abbrev returnOddInput : State := 17
@[match_pattern] abbrev finish : State := 18
@[match_pattern] abbrev rewind : State := 19
end State

/-- Blank, unary mark, and the boundary between output and remaining input. -/
abbrev Symbol := Fin 3

namespace Symbol
@[match_pattern] abbrev blank : Symbol := 0
@[match_pattern] abbrev mark : Symbol := 1
@[match_pattern] abbrev boundary : Symbol := 2
end Symbol

/-- The ordinary unaccelerated Collatz step, including `1 ↦ 4`. -/
def collatzStep (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

local notation "goL" => fun (write : Symbol) (target : State) =>
  some (Instruction.mk write Turing.Dir.left target)

local notation "goR" => fun (write : Symbol) (target : State) =>
  some (Instruction.mk write Turing.Dir.right target)

/-- Scan the unary input for length one and parity. Work from the right end, replacing each
pair of marks by one mark on the left of the boundary in the even case. In the odd case,
replace each mark by three on the left and turn the boundary itself into the extra mark.
Finally install a fresh boundary to the left of the result and return to `start`. -/
def machine : Machine State Symbol where
  transition
    | .start, .boundary => goR .boundary .first
    | .first, .mark => goR .mark .second
    | .first, .blank => goL .blank .start
    | .second, .blank => none
    | .second, .mark => goR .mark .scanEven
    | .scanEven, .mark => goR .mark .scanOdd
    | .scanOdd, .mark => goR .mark .scanEven
    | .scanEven, .blank | .returnEvenInput, .blank => goL .blank .eraseEvenFirst
    | .scanOdd, .blank | .returnOddInput, .blank => goL .blank .eraseOdd
    | .eraseEvenFirst, .mark => goL .blank .eraseEvenSecond
    | .eraseEvenSecond, .mark => goL .blank .crossEvenInput
    | .crossEvenInput, .mark => goL .mark .crossEvenInput
    | .crossEvenInput, .boundary => goL .boundary .appendEven
    | .appendEven, .mark => goL .mark .appendEven
    | .appendEven, .blank => goR .mark .returnEvenOutput
    | .returnEvenOutput, .mark => goR .mark .returnEvenOutput
    | .returnEvenOutput, .boundary => goR .boundary .returnEvenInput
    | .returnEvenInput, .mark => goR .mark .returnEvenInput
    | .eraseOdd, .mark => goL .blank .crossOddInput
    | .crossOddInput, .mark => goL .mark .crossOddInput
    | .crossOddInput, .boundary => goL .boundary .appendOddFirst
    | .appendOddFirst, .mark => goL .mark .appendOddFirst
    | .appendOddFirst, .blank => goL .mark .appendOddSecond
    | .appendOddSecond, .blank => goL .mark .appendOddThird
    | .appendOddThird, .blank => goR .mark .returnOddOutput
    | .returnOddOutput, .mark => goR .mark .returnOddOutput
    | .returnOddOutput, .boundary => goR .boundary .returnOddInput
    | .returnOddInput, .mark => goR .mark .returnOddInput
    | .eraseEvenFirst, .boundary => goL .blank .finish
    | .eraseOdd, .boundary => goL .mark .finish
    | .finish, .mark => goL .mark .finish
    | .finish, .blank => goR .boundary .rewind
    | .rewind, symbol => goL symbol .start
    | _, _ => none

/-- Place the head on the boundary at `head`, with `n` unary marks immediately to its right. -/
def inputAt (head : Int) (n : Nat) : Config State Symbol :=
  ⟨.start, head, Turing.Tape.mk₁ (.boundary :: List.replicate n .mark)⟩

/-- Input starts with its boundary at cell zero. All cells outside the encoding are blank. -/
def input (n : Nat) : Config State Symbol := inputAt 0 n

/-- Busy Beaver Project notation for this 20-state, three-symbol transition table. -/
def notationCode : String :=
  let renderCell : Option (Instruction State Symbol) → String
    | none => "---"
    | some i => String.ofList
        [Char.ofNat ('0'.toNat + i.write.val), if i.move = .left then 'L' else 'R',
          Char.ofNat ('A'.toNat + i.target.val)]
  "_".intercalate (List.ofFn fun q : State =>
    String.join (List.ofFn fun s : Symbol => renderCell (machine.transition q s)))

/-- Read a Busy Beaver Project table of the same dimensions as `machine`. -/
def parseNotation? (source : String) : Option (Machine State Symbol) := do
  let p ← (Program.parse source).toOption
  if h : p.maxState = 19 ∧ p.maxSymbol = 2 then
    return cast (by unfold State Symbol; rw [h.1, h.2]) p.machine
  else none

end Silmaril.Computability.CollatzTM
