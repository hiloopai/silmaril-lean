module

public import Silmaril.Computability.BusyBeaver.Defs
import Std.Data.HashMap

public section

/-!
The named transition format emitted by Wade's NQL compiler. Dimensions are
supplied by the caller, and the first row names the entry. Each row lists its
state followed by `=` and one write/direction/target triple per read symbol.
Decimal writes, lowercase `l` and `r`, and the reserved target `HALT` are used.
The canonical text has single ASCII spaces and an LF after each row.
-/

namespace Silmaril.Computability.BusyBeaver

/-- A resolved instruction with its source write and move, even for a terminal target. -/
structure NamedInstruction (states symbols : Nat) where
  write : Fin symbols
  move : Turing.Dir
  target : Option (Fin states)
  deriving DecidableEq

/-- Source row order supplies state indices, and column order supplies read-symbol indices. -/
structure NamedTable (states symbols : Nat) where
  rows : Vector (String × Vector (NamedInstruction states symbols) symbols) states

/-- Errors retain the zero-based source row when one is available. -/
inductive NamedTableError
  | emptyDimensions
  | missingFinalNewline
  | wrongRowCount (expected actual : Nat)
  | malformedRow (row : Nat)
  | invalidEntry (row : Nat)
  | duplicateState (row : Nat) (name : String)
  | wrongColumnCount (row expected actual : Nat)
  | invalidWrite (row : Nat) (token : String)
  | invalidDirection (row : Nat) (token : String)
  | unknownTarget (row : Nat) (name : String)
  deriving DecidableEq, Repr

namespace NamedTable

private def parseRow (row : Nat) (line : String) :
    Except NamedTableError (String × List String) :=
  match line.splitOn " " with
  | name :: "=" :: tokens =>
    if name.isEmpty || name == "HALT" ||
        !(name.toList.all fun c => '!' ≤ c && c ≤ '~' && c != '=') then
      .error (.malformedRow row)
    else if name.endsWith "(entry)" != (row == 0) then
      .error (.invalidEntry row)
    else
      .ok (name, tokens)
  | _ => .error (.malformedRow row)

private def parseCells {states symbols : Nat} (row : Nat)
    (names : Std.HashMap String (Fin states)) :
    List String → Except NamedTableError (List (NamedInstruction states symbols))
  | [] => .ok []
  | write :: direction :: target :: rest => do
    let some w := write.toNat? | throw (.invalidWrite row write)
    unless toString w == write do throw (.invalidWrite row write)
    if hWrite : w < symbols then
      let move ← match direction with
        | "l" => pure Turing.Dir.left
        | "r" => pure Turing.Dir.right
        | _ => throw (.invalidDirection row direction)
      let next ← if target == "HALT" then pure none else
        match names[target]? with
        | some q => pure (some q)
        | none => throw (.unknownTarget row target)
      return ⟨⟨w, hWrite⟩, move, next⟩ :: (← parseCells row names rest)
    else
      throw (.invalidWrite row write)
  | _ => .error (.malformedRow row)

/-- Parse the named format, check dimensions, and resolve all targets within the typed table.
Only the reserved target `HALT` denotes an exit. -/
def parse (states symbols : Nat) (source : String) :
    Except NamedTableError (NamedTable states symbols) := do
  if states == 0 || symbols == 0 then throw .emptyDimensions
  let "" :: reversed := (source.splitOn "\n").reverse | throw .missingFinalNewline
  let lines := reversed.reverse.toArray
  if hSize : lines.size = states then
    let rows : Vector String states := ⟨lines, hSize⟩
    let rows ← rows.mapIdxM parseRow
    let mut names : Std.HashMap String (Fin states) := {}
    for q in List.finRange states do
      let name := (rows.get q).1
      if names.contains name then throw (.duplicateState q.val name)
      names := names.insert name q
    let checked ← rows.mapIdxM fun row (name, tokens) => do
      let cells ← parseCells row names tokens
      let cells := cells.toArray
      if hWidth : cells.size = symbols then
        return (name, ⟨cells, hWidth⟩)
      else
        throw (.wrongColumnCount row symbols cells.size)
    return ⟨checked⟩
  else
    throw (.wrongRowCount states lines.size)

/-- Render the exact named instructions, including the write and move of a terminal cell. -/
def render {states symbols : Nat} (table : NamedTable states symbols) : String :=
  String.join <| table.rows.toList.map fun (name, cells) =>
    let triples := cells.toList.map fun cell =>
      let direction := match cell.move with
        | .left => "l"
        | .right => "r"
      let target := match cell.target with
        | none => "HALT"
        | some q => (table.rows.get q).1
      s!"{cell.write.val} {direction} {target}"
    s!"{name} = {" ".intercalate triples}\n"

/-- Project the table to BB attempted-halt semantics. A terminal cell halts in one attempt
and leaves the tape unchanged, just like an undefined BB transition. -/
@[expose] def toMachine {states symbols : Nat} (table : NamedTable states symbols) :
    Machine (Fin states) (Fin symbols) :=
  ⟨fun state symbol =>
    let cell := ((table.rows.get state).2).get symbol
    cell.target.map fun next => ⟨cell.write, cell.move, next⟩⟩

/-- Preserve the source exit's write and move by entering control state `none`. This state
has no row, so a BB run that counts the later undefined attempt counts one extra step. -/
@[expose] def toPhysicalMachine {states symbols : Nat} (table : NamedTable states symbols) :
    Machine (Option (Fin states)) (Fin symbols) :=
  ⟨fun state symbol => state.map fun q =>
    let cell := ((table.rows.get q).2).get symbol
    ⟨cell.write, cell.move, cell.target⟩⟩

/-- Embed a working configuration into the physical semantics. -/
@[expose] def workingConfig {states symbols : Nat} [Inhabited (Fin symbols)]
    (c : Config (Fin states) (Fin symbols)) : Config (Option (Fin states)) (Fin symbols) :=
  ⟨some c.state, c.head, c.tape⟩

end NamedTable
end Silmaril.Computability.BusyBeaver
