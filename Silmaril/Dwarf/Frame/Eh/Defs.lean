module

public import Silmaril.Dwarf.Frame.Encoding.Defs

/-! # ELF x86-64 exception frames with zR augmentation

This is an ABI profile of .eh_frame, separate from DWARF .debug_frame.
See docs/ssa/dwarf/frame.md for source and relocation obligations.
-/

@[expose] public section
namespace Silmaril.Dwarf.Frame.Eh

open Wire (Cursor)

/-- File and virtual coordinates of an uncompressed section. The caller
asserts that link-time relocations affecting these bytes are resolved. -/
structure Source where
  file : ByteArray
  offset : Nat
  size : Nat
  address : Nat
  resolved : Bool

inductive Fault where
  | unresolved | sourceBounds
  | wire (pos : Nat) (cause : Wire.Error)
  | recordLength (pos length : Nat)
  | trailingBytes (pos : Nat)
  | cieHeader (pos : Nat)
  | reference (pos distance : Nat)
  | missingCie (pos target : Nat)
  | initialLocation (pos : Nat)
  | range (pos : Nat)
  | augmentation (pos : Nat)
  | setLoc (pos : Nat)
  | cfi (cause : DecodeError)
  deriving DecidableEq, Repr

def Source.bytes (s : Source) : ByteArray := s.file.extract s.offset (s.offset + s.size)

def Source.Valid (s : Source) : Prop :=
  s.resolved = true ∧ s.offset + s.size ≤ s.file.size ∧
    s.address % 4 = 0 ∧ s.address < 2^64 ∧ s.address + s.size ≤ 2^64

/-- The PC base is the address of the first encoded byte. Reject null
encodings, targets at zero and arithmetic wraparound. -/
def relative (base raw : Nat) : Option Nat :=
  let displacement := if raw < 2^31 then (raw : Int) else (raw : Int) - 2^32
  let target := (base : Int) + displacement
  if base < 2^64 ∧ 0 < raw ∧ raw < 2^32 ∧ 0 < target ∧ target < 2^64 then
    some target.toNat
  else none

/-- A signed displacement in the sdata4 interval with the given bit pattern. -/
def Relative (base raw target : Nat) : Prop :=
  base < 2^64 ∧ 0 < raw ∧ raw < 2^32 ∧ 0 < target ∧ target < 2^64 ∧
    ∃ d : Int, -(2^31) ≤ d ∧ d < 2^31 ∧
      (d = raw ∨ d + 2^32 = raw) ∧ (base : Int) + d = target

/-- Version 1, zR, code factor 1, data factor -8, RIP, one byte of
augmentation data, DW_EH_PE_pcrel | DW_EH_PE_sdata4. -/
def header : List UInt8 := [1, 0x7a, 0x52, 0, 1, 0x78, 16, 1, 0x1b]

/-- Explicit SysV preserved GPR defaults. CIE instructions can override
them, including with undefined. RSP and RIP get no implicit rule. -/
def preserved : List Nat := [3, 6, 12, 13, 14, 15]

def common (edits : List Edit) : Cie :=
  ⟨.w64, 1, -8, 16, preserved.map (fun r => .column r .sameValue) ++ edits⟩

/-- DW_CFA_set_loc would require ABI-specific address decoding. -/
def ordinary : Instr → Bool
  | .setLoc _ => false
  | _ => true

def program (c : Cursor) : Except Fault (List Instr) := do
  let ops ← (Decode.stream (Decode.instruction .little .w64 (-8)) c).mapError Fault.cfi
  if ops.all ordinary then return ops else throw (.setLoc c.pos)

def readCommon (c : Cursor) : Except Fault Cie :=
  Grammar.field Fault.wire (Wire.take 9) (fun slice tail => do
    if slice.bytes ≠ header then throw (.cieHeader c.pos)
    let ops ← program tail
    let edits ← (ops.mapM (Decode.initialEdit c.pos)).mapError Fault.cfi
    let cie := common edits
    let _ ← cie.initialize.mapError fun why => Fault.cfi (.program c.pos why)
    return cie) c

structure Pending where
  offset : Nat
  target : Nat
  start : Nat
  size : Nat
  ops : List Instr

def Pending.fde (p : Pending) (cie : Cie) : Fde := ⟨cie, p.start, p.size, p.ops⟩

def readFrame (address offset target : Nat) (c : Cursor) : Except Fault Pending :=
  Grammar.field Fault.wire (Wire.uint .little 4) (fun raw mid =>
    match relative (address + c.pos) raw with
    | none => .error (.initialLocation c.pos)
    | some start =>
      Grammar.field Fault.wire (Wire.uint .little 4) (fun size a =>
        if 0 < size ∧ size < 2^31 ∧ start + size ≤ 2^64 then
          Grammar.field Fault.wire (Wire.uint .little 1) (fun n tail =>
            if n = 0 then (program tail).map (⟨offset, target, start, size, ·⟩)
            else .error (.augmentation a.pos)) a
        else .error (.range mid.pos)) mid) c

inductive Record where
  | cie (offset : Nat) (value : Cie)
  | fde (value : Pending)

def readRecord (address offset : Nat) (body : Cursor) : Except Fault Record :=
  Grammar.field Fault.wire (Wire.uint .little 4) (fun id c =>
    if id = 0 then (readCommon c).map (.cie offset)
    else if 4 < id ∧ id ≤ body.pos then
      (readFrame address offset (body.pos - id) c).map .fde
    else .error (.reference body.pos id)) body

/-- A zero length terminates the section and cannot hide later records. -/
def scan (address : Nat) : Nat → Cursor → Except Fault (List Record)
  | 0, c => if c.pos = c.limit then .ok [] else .error (.recordLength c.pos 0)
  | fuel + 1, c =>
    if c.pos = c.limit then .ok [] else
    Grammar.field Fault.wire (Wire.uint .little 4) (fun n mid =>
      if n = 0 then
        if mid.pos = mid.limit then .ok [] else .error (.trailingBytes mid.pos)
      else if n % 4 = 0 ∧ n < 0xfffffff0 then
        Grammar.field Fault.wire (Wire.take n) (fun body rest =>
          (readRecord address c.pos body).bind fun item =>
            (scan address fuel rest).map (item :: ·)) mid
      else .error (.recordLength c.pos n)) c

def Record.common? : Record → Option (Nat × Cie)
  | .cie off value => some (off, value)
  | .fde _ => none

def Record.pending? : Record → Option Pending
  | .cie .. => none
  | .fde p => some p

def link (cies : List (Nat × Cie)) (p : Pending) : Except Fault Description :=
  match cies.filter (fun c => c.1 == p.target) with
  | [(_, cie)] =>
    let f := p.fde cie
    (f.compile.mapError (fun e => Fault.cfi (.program p.offset e))).map
      (⟨p.offset, p.target, f, ·⟩)
  | _ => .error (.missingCie p.offset p.target)

/-- Read linked ELF exception frames. The result uses the shared unwind
IR. No format detection, relocation, or fallback to .debug_frame occurs. -/
def decode (src : Source) : Except Fault DebugFrame :=
  if !src.resolved then .error .unresolved
  else if src.offset + src.size ≤ src.file.size ∧ src.address % 4 = 0 ∧
      src.address < 2^64 ∧ src.address + src.size ≤ 2^64 then
    (scan src.address src.size (.ofBytes src.bytes)).bind fun records =>
      let cies := records.filterMap Record.common?
      ((records.filterMap Record.pending?).mapM (link cies)).map fun ds => ⟨cies, ds⟩
  else .error .sourceBounds

/-- Independent field relations. Augmentation and alignment factors in the
CIE are restricted to the literal canonical prefix above. -/
def CommonBody (c : Cursor) (cie : Cie) : Prop :=
  ∃ slice tail edits, Wire.Partition c slice tail 9 ∧ slice.bytes = header ∧
    Encoding.Program .little .w64 (-8) tail (edits.map Instr.edit) ∧
    cie = common edits ∧ ∃ rules, cie.initialize = .ok rules

def FrameBody (address : Nat) (c : Cursor) (p : Pending) : Prop :=
  ∃ raw mid aug tail, Wire.Field .little 4 c raw mid ∧
    Relative (address + c.pos) raw p.start ∧ Wire.Field .little 4 mid p.size aug ∧
    0 < p.size ∧ p.size < 2^31 ∧ p.start + p.size ≤ 2^64 ∧ Wire.Field .little 1 aug 0 tail ∧
    Encoding.Program .little .w64 (-8) tail p.ops ∧ p.ops.all ordinary = true

def Body (address offset : Nat) (body : Cursor) : Record → Prop
  | .cie off value => off = offset ∧ ∃ c, Wire.Field .little 4 body 0 c ∧ CommonBody c value
  | .fde p => p.offset = offset ∧ ∃ distance c, Wire.Field .little 4 body distance c ∧
      4 < distance ∧ p.target + distance = body.pos ∧ FrameBody address c p

/-- Every record, in order, through the exact section end. -/
inductive Records (address : Nat) : Cursor → List Record → Prop where
  | done {c} (endPos : c.pos = c.limit) : Records address c []
  | zero {c mid} (marker : Wire.Field .little 4 c 0 mid)
      (endPos : mid.pos = mid.limit) : Records address c []
  | next {c mid body rest n item items} (length : Wire.Field .little 4 c n mid)
      (valid : 0 < n ∧ n % 4 = 0 ∧ n < 0xfffffff0) (split : Wire.Partition mid body rest n)
      (head : Body address c.pos body item) (tail : Records address rest items) :
      Records address c (item :: items)

def pending (d : Description) : Pending :=
  ⟨d.offset, d.cieOffset, d.fde.start, d.fde.size, d.fde.program⟩

/-- Both inventories agree exactly with the source records. Each FDE links
to one CIE at the referenced section offset and compiles to its stored rows. -/
def Source.Describes (src : Source) (s : DebugFrame) : Prop :=
  src.Valid ∧ s.Linked ∧ ∃ items, Records src.address (.ofBytes src.bytes) items ∧
    s.cies = items.filterMap Record.common? ∧
    s.descriptions.map pending = items.filterMap Record.pending?

end Silmaril.Dwarf.Frame.Eh
