module

public import Silmaril.Dwarf.Macros.Grammar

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

/-- The legacy list takes its file numbering from the CU. -/
inductive Profile where
  | macinfo (lineTable : Nat)
  | dwarf5
  deriving DecidableEq, Repr

def stringAt (str : Option ByteArray) (off : Nat) : Except Issue (List UInt8) := do
  let c ← (resolve (fun _ => str) ⟨.str, off⟩).mapError Issue.field
  return (← (zbytes c).mapError Issue.field).1

def entries (e : Endian) (v5 : Bool) (width : Nat) (table : Option Nat)
    (str : Option ByteArray) : Nat → List Op → Parser (List Op)
  | 0, _ => throw (.malformed "missing macro terminator")
  | k + 1, acc => do
    let op ← field (uint e 1)
    if op == 0 then return acc.reverse
    let next ←
      if op == 1 || op == 2 || (v5 && (op == 5 || op == 6)) then do
        let line ← field uleb
        let text ← if op ≤ 2 then field zbytes else do
          let off ← field (uint e width)
          liftM (stringAt str off)
        if text.isEmpty then throw (.malformed "empty macro operand")
        pure (Op.event (if op == 1 || op == 5 then .define line text else .undefine line text))
      else if op == 3 then do
        let some base := table | throw (.malformed "start_file without line table")
        let line ← field uleb
        let index ← field uleb
        pure (.event (.enter line ⟨base, index⟩))
      else if op == 4 then pure (.event .leave)
      else if op == 7 && v5 then do
        let off ← field (uint e width)
        pure (.includeUnit off)
      else throw (.unsupported "macro opcode")
    entries e v5 width table str k (next :: acc)

/-- One zero-terminated list. The version 5 header has no initial length. -/
def readUnit (e : Endian) (p : Profile) (str : Option ByteArray) : Parser MacroUnit := do
  let start := (← get).pos
  let ops ← match p with
    | .macinfo base => entries e false 0 (some base) str (← get).remaining []
    | .dwarf5 => do
      unless (← field (uint e 2)) == 5 do throw (.unsupported "macro version")
      let flags ← field (uint e 1)
      unless flags < 4 do throw (.unsupported "macro flags or operand table")
      let width := if flags % 2 == 0 then 4 else 8
      let table ← if flags ≥ 2 then do pure (some (← field (uint e width))) else pure none
      entries e true width table str (← get).remaining []
  return ⟨start, ops⟩

/-- Enumerate complete units so imports can only target a known unit boundary. -/
def readSection (e : Endian) (p : Profile) (str : Option ByteArray) :
    Parser (List MacroUnit) := do
  let mut units := []
  for _ in [0:(← get).remaining] do
    if (← get).remaining == 0 then break
    units := (← readUnit e p str) :: units
  return units.reverse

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
