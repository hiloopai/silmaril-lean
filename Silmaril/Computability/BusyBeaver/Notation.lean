module

public import Silmaril.Computability.BusyBeaver.Defs

public section

/-!
# Busy Beaver Project machine notation

The linear format in §2 of `bbchallenge-2025-bb5` consists of underscore-separated rows in state
order (`A` first), with adjacent three-character cells in read-symbol order (`0` first). A cell is
`---` or a decimal digit, `L` or `R`, and an uppercase ASCII letter. As in the paper, a target
letter outside the declared state range marks a halt. Its write and move fields are retained in
the AST and have no effect on execution, just like `---`.
-/

namespace Silmaril.Computability.BusyBeaver

/-- An undefined entry or a written instruction. A target is the zero-based letter index. -/
inductive Cell
  | undefined
  | instruction (write : Nat) (move : Turing.Dir) (target : Nat)
  deriving DecidableEq

/-- The surface transition table, indexed by state row and read-symbol column. -/
structure Table where
  rows : Array (Array Cell)
  deriving DecidableEq

/-- Locations are zero-based state rows and read-symbol columns. -/
inductive NotationError
  | malformedCell (row column : Nat)
  | invalidStateCount (count : Nat)
  | invalidSymbolCount (count : Nat)
  | wrongRowWidth (row expected actual : Nat)
  | invalidWrite (row column write : Nat)
  | invalidTarget (row column target : Nat)
  deriving Repr, DecidableEq

private def parseCell (row column : Nat) (write move target : Char) : Except NotationError Cell :=
  if write == '-' && move == '-' && target == '-' then
    .ok .undefined
  else if write < '0' || write > '9' || target < 'A' || target > 'Z' then
    .error (.malformedCell row column)
  else
    let write := write.toNat - '0'.toNat
    let target := target.toNat - 'A'.toNat
    match move with
    | 'L' => .ok (.instruction write .left target)
    | 'R' => .ok (.instruction write .right target)
    | _ => .error (.malformedCell row column)

private def parseRow (row : Nat) : List Char → Array Cell → Except NotationError (Array Cell)
  | [], cells => .ok cells
  | write :: move :: target :: rest, cells => do
    let cell ← parseCell row cells.size write move target
    parseRow row rest (cells.push cell)
  | _, cells => .error (.malformedCell row cells.size)

/-- Parse the lexical format. Shape and symbol ranges are checked by `Table.elaborate`. -/
def Table.parse (source : String) : Except NotationError Table := do
  let mut rows := #[]
  for row in source.splitOn "_" do
    rows := rows.push (← parseRow rows.size row.toList #[])
  return ⟨rows⟩

private def elaborateCell (maxState maxSymbol row column : Nat) : Cell →
    Except NotationError (Option (Instruction (Fin (maxState + 1)) (Fin (maxSymbol + 1))))
  | .undefined => .ok none
  | .instruction write move target => do
    if hWrite : write < maxSymbol + 1 then
      if target < 26 then
        -- An uppercase target outside the table denotes an attempted halt.
        return if hTarget : target < maxState + 1 then
          some ⟨⟨write, hWrite⟩, move, ⟨target, hTarget⟩⟩
        else none
      else throw (.invalidTarget row column target)
    else throw (.invalidWrite row column write)

/-- Validate dimensions and cell references, then build a total lookup into the typed table.
The surface alphabet and state names limit the table to 10 columns and 26 rows. -/
def Table.elaborate (table : Table) : Except NotationError Program := do
  let rows := table.rows
  if hRows : 0 < rows.size ∧ rows.size ≤ 26 then
    let width := rows[0]'(hRows.1) |>.size
    if hWidth : 0 < width ∧ width ≤ 10 then
      let maxState := rows.size - 1
      let maxSymbol := width - 1
      let typedRows : Vector (Array Cell) (maxState + 1) := ⟨rows, by omega⟩
      let transitions ← typedRows.mapIdxM fun row cells =>
        if hSize : cells.size = width then
          let typedCells : Vector Cell (maxSymbol + 1) := ⟨cells, by omega⟩
          typedCells.mapIdxM (elaborateCell maxState maxSymbol row)
        else throw (.wrongRowWidth row width cells.size)
      return ⟨maxState, maxSymbol, ⟨fun state symbol => (transitions.get state).get symbol⟩⟩
    else throw (.invalidSymbolCount width)
  else throw (.invalidStateCount rows.size)

/-- Read and validate a Busy Beaver Project machine code. State `A` and symbol `0` are the
inhabitants used by `Machine.initial` for the elaborated machine. -/
def Program.parse (source : String) : Except NotationError Program :=
  (Table.parse source).bind Table.elaborate

end Silmaril.Computability.BusyBeaver
