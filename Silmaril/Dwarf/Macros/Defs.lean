module

public import Silmaril.Dwarf.Macros.Encoding
public import Silmaril.Dwarf.Macros.History

/-! # DWARF preprocessing information (§6.3) -/

@[expose] public section
namespace Silmaril.Dwarf.Macros
open Wire

/-- A file index is relative to a particular line table. -/
structure File where
  table : Nat
  index : Nat
  deriving DecidableEq, Repr

/-- Preprocessor events in encounter order. Preserve the raw directive operand. -/
inductive Event where
  | define (line : Nat) (operand : List UInt8)
  | undefine (line : Nat) (operand : List UInt8)
  | enter (line : Nat) (file : File)
  | leave
  deriving DecidableEq, Repr

inductive Op where
  | event (event : Event)
  | includeUnit (offset : Nat)
  deriving DecidableEq, Repr

structure MacroUnit where
  start : Nat
  ops : List Op
  deriving DecidableEq, Repr

def stringAt (str : Option ByteArray) (off : Nat) : Except Issue (List UInt8) := do
  let c ← (resolve (fun _ => str) ⟨.str, off⟩).mapError Issue.field
  return (← (zbytes c).mapError Issue.field).1

/-- Compatibility projection for callers with a single string section.
A reference needing another object or CU cannot be silently ignored. -/
def simpleOperand (strings : Option ByteArray) (operand : Operand) : Except Issue Bytes := do
  let text ← match operand with
    | .literal bs => pure bs
    | .localString off => stringAt strings off
    | _ => throw (.unsupported "macro string context")
  if text.isEmpty then throw (.malformed "empty macro operand")
  return text

def simpleOp (strings : Option ByteArray) (table : Option Nat) : Record → Except Issue Op
  | .define line arg => do return .event (.define line (← simpleOperand strings arg))
  | .undefine line arg => do return .event (.undefine line (← simpleOperand strings arg))
  | .enter line index =>
    match table with
    | none => .error (.malformed "start_file without line table")
    | some off => .ok (.event (.enter line ⟨off, index⟩))
  | .leave => .ok (.event .leave)
  | .includeUnit false off => .ok (.includeUnit off)
  | .includeUnit true _ => .error (.unsupported "supplementary macro unit")
  | .extension .. => .error (.unsupported "vendor macro semantics")

def Records.simple (u : Records) (strings : Option ByteArray) : Except Issue MacroUnit := do
  return ⟨u.start, ← u.entries.mapM (simpleOp strings u.header.lineTable)⟩

def entries (e : Endian) (v5 : Bool) (width : Nat) (table : Option Nat)
    (str : Option ByteArray) (fuel : Nat) (acc : List Op) : Parser (List Op) := do
  if v5 && width ≠ 4 && width ≠ 8 then throw (.malformed "macro offset width")
  let fmt := if width = 4 then Format.dwarf32 else .dwarf64
  let h := Header.mk (if v5 then some fmt else none) table []
  let rs ← collect (Encoding.record e h).read fuel []
  return acc.reverse ++ (← liftM (rs.mapM (simpleOp str table)))

/-- One complete unit for direct and inline strings. -/
def readUnit (e : Endian) (p : Profile) (str : Option ByteArray) : Parser MacroUnit := do
  let unit ← (Encoding.unit e p).read
  liftM (unit.simple str)

/-- Compatibility API. Use scanSection to retain every reference and extension. -/
def readSection (e : Endian) (p : Profile) (str : Option ByteArray) :
    Parser (List MacroUnit) := do
  let units ← (Encoding.units e p).read
  liftM (units.mapM (·.simple str))

/-- Expand imports in place. A global operation budget bounds repeated imports
and cycles. Unknown targets and exhausting the budget never yield a partial trace. -/
def expand (units : List MacroUnit) : Nat → List Op → List Event → Except Issue (List Event)
  | _, [], acc => .ok acc.reverse
  | 0, _ :: _, _ => .error (.unsupported "macro expansion budget")
  | k + 1, .event ev :: rest, acc => expand units k rest (ev :: acc)
  | k + 1, .includeUnit off :: rest, acc =>
    match units.filter (·.start == off) with
    | [u] => expand units k (u.ops ++ rest) acc
    | _ => .error (.malformed "missing or ambiguous macro unit")

def trace (units : List MacroUnit) (root budget : Nat) : Except Issue (List Event) :=
  expand units budget [.includeUnit root] []

/-- Grammar of import expansion, independent of the work list and its budget. -/
inductive Expands (units : List MacroUnit) : List Op → List Event → Prop where
  | nil : Expands units [] []
  | event (ev : Event) {ops evs} :
      Expands units ops evs → Expands units (.event ev :: ops) (ev :: evs)
  | imported (u : MacroUnit) {off rest first last} :
      units.filter (·.start == off) = [u] →
      Expands units u.ops first → Expands units rest last →
      Expands units (.includeUnit off :: rest) (first ++ last)

/-- Well-nested file stack. Definitions before entering the main file are allowed. -/
inductive Nested : Nat → List Event → Prop where
  | done : Nested 0 []
  | define {depth line text rest} : Nested depth rest → Nested depth (.define line text :: rest)
  | undefine {depth line text rest} : Nested depth rest → Nested depth (.undefine line text :: rest)
  | enter {depth line file rest} : Nested (depth + 1) rest → Nested depth (.enter line file :: rest)
  | leave {depth rest} : Nested depth rest → Nested (depth + 1) (.leave :: rest)

def balanced : Nat → List Event → Bool
  | depth, [] => depth == 0
  | depth, .enter .. :: rest => balanced (depth + 1) rest
  | 0, .leave :: _ => false
  | depth + 1, .leave :: rest => balanced depth rest
  | depth, _ :: rest => balanced depth rest

/-- Compare with an independently supplied preprocessing log, preserving order. -/
def validate (actual expected : List Event) : Bool :=
  balanced 0 actual && decide (actual = expected)

end Silmaril.Dwarf.Macros
end
