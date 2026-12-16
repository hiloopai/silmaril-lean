module

public import Silmaril.Dwarf.Macros.Grammar

/-! # DWARF 4 §§6.3, 7.22 and DWARF 5 §§6.3, 7.23 macro units -/

@[expose] public section
namespace Silmaril.Dwarf.Macros

/-- The legacy list takes its file numbering from the CU. -/
inductive Profile where
  | macinfo (lineTable : Nat)
  | dwarf5
  deriving DecidableEq, Repr

abbrev Bytes := List UInt8

/-- Preserve the reference domain until an owning CU and object are known. -/
inductive Operand where
  | literal (text : Bytes)
  | localString (offset : Nat)
  | supplementary (offset : Nat)
  | indexed (index : Nat)
  deriving DecidableEq, Repr

inductive Value where
  | unsigned (n : Nat) | signed (n : Int) | bytes (data : Bytes)
  deriving DecidableEq, Repr

inductive Record where
  | define (line : Nat) (text : Operand)
  | undefine (line : Nat) (text : Operand)
  | enter (line index : Nat)
  | leave
  | includeUnit (supplementary : Bool) (offset : Nat)
  | extension (opcode : Nat) (args : List Value)
  deriving DecidableEq, Repr

structure Header where
  /-- No offset-size flag or unit header in v4. -/
  format : Option Wire.Format
  lineTable : Option Nat
  declarations : List (Nat × List Nat)
  deriving DecidableEq, Repr

structure Records where
  start : Nat
  stop : Nat
  header : Header
  entries : List Record
  deriving DecidableEq, Repr

namespace Encoding
open Rule

/-- The v5 standard opcodes need no declaration. If supplied, the form
vector must match the actual operand layout. -/
def standard : Nat → Option (List Nat)
  | 1 | 2 => some [0x0f, 0x08]
  | 3 => some [0x0f, 0x0f]
  | 4 => some []
  | 5 | 6 => some [0x0f, 0x0e]
  | 7 | 10 => some [0x17]
  | 8 | 9 => some [0x0f, 0x1d]
  | 11 | 12 => some [0x0f, 0x1a]
  | _ => none

/-- §6.3.1 whitelist. Reference forms in vendor records remain opaque. -/
def argument (e : Wire.Endian) (fmt : Wire.Format) (form : Nat) : Option (Rule Value) :=
  let fixed := fun n => some (Value.unsigned <$> number e n)
  let block := fun (size : Rule Nat) => some (do
    let data ← slice (← size)
    return Value.bytes data.bytes)
  match form with
  | 0x03 => block (number e 2)
  | 0x04 => block (number e 4)
  | 0x05 | 0x26 => fixed 2
  | 0x06 | 0x28 => fixed 4
  | 0x07 => fixed 8
  | 0x08 => some (Value.bytes <$> string)
  | 0x09 => block unsigned
  | 0x0a => block byte
  | 0x0b | 0x0c | 0x25 => fixed 1
  | 0x0d => some (Value.signed <$> signed)
  | 0x0e | 0x17 | 0x1d | 0x1f => fixed fmt.offsetSize
  | 0x0f | 0x1a => some (Value.unsigned <$> unsigned)
  | 0x1e => block (pure 16)
  | 0x27 => fixed 3
  | _ => none

def declaration (e : Wire.Endian) (fmt : Wire.Format) : Rule (Nat × List Nat) := do
  let code ← byte
  let count ← unsigned
  if count > (← cursor).remaining then reject (.malformed "macro operand count")
  let forms := (← slice count).bytes.map UInt8.toNat
  match standard code with
  | some expected =>
    if forms ≠ expected then reject (.malformed "standard macro declaration")
  | none =>
    if code < 0xe0 then reject (.unsupported "reserved macro declaration")
    unless forms.all (fun form => (argument e fmt form).isSome) do
      reject (.unsupported "macro operand form")
  return (code, forms)

def header (e : Wire.Endian) : Profile → Rule Header
  | .macinfo base => value ⟨none, some base, []⟩
  | .dwarf5 => do
    if (← number e 2) ≠ 5 then reject (.unsupported "macro version")
    let flags ← byte
    if flags ≥ 8 then reject (.unsupported "macro flags")
    let fmt := if flags % 2 = 0 then Wire.Format.dwarf32 else .dwarf64
    let base ← if flags / 2 % 2 = 1 then some <$> number e fmt.offsetSize else pure none
    let ds ← if flags ≥ 4 then counted (declaration e fmt) (← byte) else pure []
    unless (ds.map Prod.fst).Nodup do reject (.malformed "duplicate macro declaration")
    return ⟨some fmt, base, ds⟩

def directive (define : Bool) (text : Rule Operand) : Rule Record := do
  let line ← unsigned
  let operand ← text
  return if define then .define line operand else .undefine line operand

def other (e : Wire.Endian) (h : Header) (code : Nat) : Rule Record := do
  match h.format with
  | none =>
    if code ≠ 255 then reject (.unsupported "macinfo opcode")
    return .extension code [.unsigned (← unsigned), .bytes (← string)]
  | some fmt =>
    let off := number e fmt.offsetSize
    match code with
    | 5 | 6 => directive (code == 5) (Operand.localString <$> off)
    | 7 | 10 => return .includeUnit (code == 10) (← off)
    | 8 | 9 => directive (code == 8) (Operand.supplementary <$> off)
    | 11 | 12 => directive (code == 11) (Operand.indexed <$> unsigned)
    | _ =>
      let some (_, forms) := h.declarations.find? (·.1 == code)
        | reject (.unsupported "undeclared macro opcode")
      let args ← forms.mapM fun form =>
        (argument e fmt form).getD (reject (.unsupported "macro operand form"))
      return .extension code args

def record (e : Wire.Endian) (h : Header) : Rule (Option Record) := do
  let code ← byte
  match code with
  | 0 => return none
  | 1 | 2 => some <$> directive (code == 1) (Operand.literal <$> string)
  | 3 =>
    if h.lineTable.isNone then reject (.malformed "start_file without line table")
    return some (.enter (← unsigned) (← unsigned))
  | 4 => return some .leave
  | _ => some <$> other e h code

/-- Boundaries include the terminating opcode. Neither format uses an initial length. -/
def unit (e : Wire.Endian) (p : Profile) : Rule Records := do
  let start := (← cursor).pos
  let h ← header e p
  let entries ← series (record e h)
  return ⟨start, (← cursor).pos, h, entries⟩

def units (e : Wire.Endian) (p : Profile) : Rule (List Records) :=
  series do
    if (← cursor).remaining = 0 then return none
    return some (← unit e p)

end Encoding

/-- Complete byte grammar, including every unit's schema, operands and terminator. -/
def Encodes (e : Wire.Endian) (p : Profile) (bs : ByteArray) (us : List Records) : Prop :=
  ∃ r, (Encoding.units e p).Matches (.ofBytes bs) us r ∧ r.pos = bs.size

def scanSection (e : Wire.Endian) (p : Profile) (bs : ByteArray) :
    Except Wire.Issue (List Records) := do
  let (us, r) ← (Encoding.units e p).read (.ofBytes bs)
  if r.pos = bs.size then .ok us else .error (.malformed "macro section extent")

end Silmaril.Dwarf.Macros
