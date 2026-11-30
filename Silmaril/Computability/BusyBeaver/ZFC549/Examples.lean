module

import Silmaril.Computability.BusyBeaver.ZFC549.Defs
import Silmaril.Computability.BusyBeaver.NamedTable.Thms
meta import Silmaril.Computability.BusyBeaver.ZFC549.Defs
meta import Silmaril.Computability.BusyBeaver.NamedTable.Defs
meta import Silmaril.Computability.BusyBeaver.Defs

namespace Silmaril.Computability.BusyBeaver.ZFC549

#guard (parsed.map NamedTable.render).toOption = some source

private def parseError (states symbols : Nat) (text : String) : Option NamedTableError :=
  match NamedTable.parse states symbols text with
  | .ok _ => none
  | .error error => some error

#guard parseError 0 2 "" = some .emptyDimensions
#guard parseError 1 1 "start(entry) = 0 r HALT" = some .missingFinalNewline
#guard parseError 2 1 "start(entry) = 0 r HALT\n" = some (.wrongRowCount 2 1)
#guard parseError 1 1 "start = 0 r HALT\n" = some (.invalidEntry 0)
#guard parseError 2 1 "start(entry) = 0 r q(entry)\nq(entry) = 0 r HALT\n" =
  some (.invalidEntry 1)
#guard parseError 3 1 "start(entry) = 0 r q\nq = 0 r HALT\nq = 0 r HALT\n" =
  some (.duplicateState 2 "q")
#guard parseError 1 2 "start(entry) = 0 r HALT\n" = some (.wrongColumnCount 0 2 1)
#guard parseError 1 1 "start(entry) = 1 r HALT\n" = some (.invalidWrite 0 "1")
#guard parseError 1 1 "start(entry) = 00 r HALT\n" = some (.invalidWrite 0 "00")
#guard parseError 1 1 "start(entry) = 0 L HALT\n" = some (.invalidDirection 0 "L")
#guard parseError 1 1 "start(entry) = 0 r missing\n" = some (.unknownTarget 0 "missing")

private def largeAlphabetRow : String :=
  "start(entry) = " ++ " ".intercalate (List.replicate 11 "10 l HALT") ++ "\n"

#guard ((NamedTable.parse 1 11 largeAlphabetRow).map NamedTable.render).toOption =
  some largeAlphabetRow

-- The source's sole terminal transition writes 1, moves right, and enters HALT.
private def terminalObservation : Option (Nat × Int × Nat × Bool) := do
  let table ← parsed.toOption
  let c : Config (Option (Fin 549)) (Fin 2) :=
    ⟨some 277, 0, Turing.Tape.mk₁ [1]⟩
  let next ← table.toPhysicalMachine.step c
  let count ← table.toMachine.haltWithinFrom 1 ⟨277, c.head, c.tape⟩
  return (count, next.head, (next.tape.nth (-1)).val, next.state.isNone)

#guard terminalObservation = some (1, 1, 1, true)

-- Source-interpreter checkpoints, with a window from head - 4 through head + 4.
private def snapshot (steps : Nat) : Option (String × Int × List Nat) := do
  let table ← parsed.toOption
  (table.toMachine.runFrom steps Machine.initial).map fun c =>
    let label := (table.rows.get c.state).1
    let bits := (List.range 9).map fun i => (c.tape.nth ((i : Int) - 4)).val
    (label, c.head, bits)

#guard snapshot 0 = some ("0(entry)", 0, [0, 0, 0, 0, 0, 0, 0, 0, 0])
#guard snapshot 1 = some ("1", -1, [0, 0, 0, 0, 0, 1, 0, 0, 0])
#guard snapshot 2 = some ("2", -2, [0, 0, 0, 0, 0, 1, 1, 0, 0])
#guard snapshot 5 = some ("3", 1, [0, 1, 1, 1, 0, 0, 0, 0, 0])
#guard snapshot 17 = some ("0(entry)", -3, [0, 0, 0, 1, 1, 1, 1, 0, 1])
#guard snapshot 64 = some ("4", -6, [1, 1, 1, 1, 1, 1, 0, 1, 0])
#guard snapshot 256 = some ("0(entry)", -12, [1, 1, 1, 1, 1, 1, 1, 1, 1])
#guard snapshot 1024 = some ("main()[00000]", -48, [0, 0, 0, 0, 0, 0, 0, 0, 0])
#guard snapshot 4096 = some ("dec.restore", -16, [1, 0, 1, 0, 0, 0, 1, 0, 1])

end Silmaril.Computability.BusyBeaver.ZFC549
