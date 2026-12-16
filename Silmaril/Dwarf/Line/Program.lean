module

public import Silmaril.Dwarf.Line.Header
public import Silmaril.Dwarf.Line.Ranges
public import Silmaril.Dwarf.Line.Files

/-!
# DWARF line number information

Use `decode` at a selected contribution, or `run` on compiler line IR.
Use `validate` separately with independent operation and source evidence.
See [the Line guide](../../../docs/ssa/dwarf/line.md).
-/

@[expose] public section

namespace Silmaril.Dwarf.Line

/-- DWARF §6.2.5.3, v4 §7.21 and v5 §7.22. The subopcode is part of the declared length. -/
def extended (e : Wire.Endian) (h : Header) : Grammar Op := do
  match ← Fields.byte with
  | 1 => return .endSequence
  | 2 => return .setAddress (← Grammar.field (Wire.address e h.addressSize))
  | 3 =>
    if h.version ≠ .v4 then Grammar.reject (.unsupported "deprecated define_file" 3)
    let name ← Grammar.field Fields.path
    return .defineFile (← Fields.legacyFile name)
  | 4 => return .setDiscriminator (← Fields.unsigned)
  | n => Grammar.reject (.unsupported "extended opcode" n)

/-- DWARF §6.2.5, v4 §7.21 and v5 §7.22. A lowered opcode base can reclassify even
a familiar opcode as special. Unknown instructions are never silent no-ops. -/
def instruction (e : Wire.Endian) (h : Header) : Grammar Op := do
  let code ← Fields.byte
  if code == 0 then
    let size ← Fields.unsigned
    let body ← Grammar.slice size
    Grammar.inside body (extended e h)
  else if code ≥ h.opcodeBase then
    return .special (UInt8.ofNat code)
  else
    match code with
    | 1 => return .copy
    | 2 => return .advancePC (← Fields.unsigned)
    | 3 => return .advanceLine (← Grammar.field Wire.sleb)
    | 4 => return .setFile (← Fields.unsigned)
    | 5 => return .setColumn (← Fields.unsigned)
    | 6 => return .negateStmt
    | 7 => return .basicBlock
    | 8 => return .constAddPC
    | 9 => return .fixedAdvancePC (← Grammar.uint e 2)
    | 10 => return .prologueEnd
    | 11 => return .epilogueBegin
    | 12 => return .setIsa (← Fields.unsigned)
    | n => Grammar.reject (.unsupported "standard opcode" n)

/-- Complete stream of nonempty instructions. No fuel or accumulator in the relation. -/
inductive Program (e : Wire.Endian) (h : Header) : Wire.Cursor → List Op → Prop where
  | done {c} : c.remaining = 0 → Program e h c []
  | more {c mid op ops} :
      (instruction e h).Accepts c op mid → mid.remaining < c.remaining →
      Program e h mid ops → Program e h c (op :: ops)

/-- Tail-recursive decoder with a structural bound of one iteration per byte. -/
def programLoop (e : Wire.Endian) (h : Header) (fuel : Nat)
    (c : Wire.Cursor) (acc : List Op) : Except Error (List Op) :=
  if c.remaining = 0 then .ok acc.reverse
  else match fuel with
    | 0 => .error (.malformed "program length")
    | n + 1 => do
      let (op, mid) ← (instruction e h).read c
      if mid.remaining < c.remaining then programLoop e h n mid (op :: acc)
      else .error (.malformed "empty instruction")

def program (e : Wire.Endian) (h : Header) (c : Wire.Cursor) : Except Error (List Op) :=
  programLoop e h c.remaining c []

/-- A contribution retains its original header, decoded IR and complete matrix. -/
structure Table where
  format : Wire.Format
  header : Header
  ops : List Op
  matrix : Matrix
  deriving Repr

/-- Format semantics for one contribution, with the exact unconsumed suffix.
This deliberately makes no statement about the represented executable. -/
def Encodes (ctx : Context) (c : Wire.Cursor) (t : Table) (rest : Wire.Cursor) : Prop :=
  ∃ body start, Wire.contribution ctx.endian c = .ok ((t.format, body), rest) ∧
    (header ctx t.format).Accepts body t.header start ∧
    Program ctx.endian t.header start t.ops ∧ Produces t.header t.ops t.matrix

/-- Decode exactly one contribution. Pass the returned cursor to decode the next. -/
def decode (ctx : Context) (c : Wire.Cursor) : Except Error (Table × Wire.Cursor) := do
  let ((fmt, body), rest) ← (Wire.contribution ctx.endian c).mapError Error.wire
  let (h, start) ← (header ctx fmt).read body
  let ops ← program ctx.endian h start
  let matrix ← (run h ops).mapError Error.machine
  return (⟨fmt, h, ops, matrix⟩, rest)

/-- Select a .debug_line contribution by a CU's DW_AT_stmt_list value. -/
def decodeAt (ctx : Context) (stmtList : Nat) : Except Error Table := do
  let start ← (Wire.resolve ctx.sections ⟨.line, stmtList⟩).mapError Error.wire
  return (← decode ctx start).1

/-- Representability, independent of whether this is a real instruction. -/
def Header.acceptsPC (h : Header) (p : PC) : Bool :=
  p.opIndex < h.maxOps && p.address < 2 ^ (8 * h.addressSize)

/-- A checked query. An invalid pointer is distinct from a gap or a line-zero row. -/
def Table.lookup (t : Table) (p : PC) : Option (List Span) :=
  if t.header.acceptsPC p then some (Line.lookup t.matrix.entries p) else none

/-- Validate all supplied pointers and compare their range attributions. -/
def Table.validate (t : Table) (pcs : List PC) (expected : PC → List (Option Source)) : Bool :=
  pcs.all t.header.acceptsPC && Line.validate t.matrix.entries pcs expected

end Silmaril.Dwarf.Line
