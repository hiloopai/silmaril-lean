module

public import Silmaril.Dwarf.Wire.Defs
public import Silmaril.Dwarf.Frame.Program.Defs

/-! # Read a relocated, uncompressed DWARF 4/5 `.debug_frame` section -/

@[expose] public section

namespace Silmaril.Dwarf.Frame

inductive DecodeError where
  | wire (atByte : Nat) (cause : Wire.Error)
  | unsupportedVersion (atByte version : Nat)
  | unsupportedAugmentation (atByte : Nat)
  | unsupportedAddressSize (atByte size : Nat)
  | unsupportedSegment (atByte : Nat)
  | unsupportedOpcode (atByte opcode : Nat)
  | unsupportedInitialInstruction (cieOffset : Nat)
  | misaligned (entryOffset : Nat)
  | badCiePointer (entryOffset target : Nat)
  | program (entryOffset : Nat) (cause : ProgramError)
  | exhausted (atByte : Nat)
  deriving DecidableEq, Repr

/-- Resolved FDE with its section-relative offsets and compiled interval table. -/
structure Description where
  offset : Nat
  cieOffset : Nat
  fde : Fde
  table : List Row

structure DebugFrame where
  cies : List (Nat × Cie)
  descriptions : List Description

/-- Materialize once for repeated PC queries. Overlap is checked at lookup time. -/
def DebugFrame.table (s : DebugFrame) : List Row :=
  s.descriptions.flatMap (·.table)

/-- Each FDE links to a unique CIE entry and has successfully compiled. -/
def DebugFrame.Linked (s : DebugFrame) : Prop :=
  ∀ d ∈ s.descriptions,
    s.cies.filter (fun p => p.1 == d.cieOffset) = [(d.cieOffset, d.fde.cie)] ∧
      d.fde.compile = .ok d.table

/-- All FDEs covering an exact instruction address. -/
def DebugFrame.covering (s : DebugFrame) (pc : Nat) : List Description :=
  s.descriptions.filter fun d => d.fde.start ≤ pc ∧ pc < d.fde.stop

/-- Reject ambiguity before inspecting rules or current state. -/
def DebugFrame.validateAt (s : DebugFrame) (pc : Nat) (m : Machine) (snap : Snapshot)
    (eval : Evaluator := rejectExpressions) : Except CheckError Unit :=
  match s.covering pc with
  | [] => .error .uncovered
  | [d] => Frame.validateAt d.table pc m snap eval
  | _ => .error .ambiguous

/-- Exactly one FDE covers the query and its instruction prefix describes
the supplied caller. No compiled row occurs in this condition. -/
def DebugFrame.CorrectAt (s : DebugFrame) (pc : Nat) (m : Machine) (snap : Snapshot)
    (eval : Evaluator := rejectExpressions) : Prop :=
  ∃ d, s.covering pc = [d] ∧ d.fde.CorrectAt pc m snap eval

namespace Decode

abbrev Read (α : Type) := StateT Wire.Cursor (Except DecodeError) α

def read {α : Type} (r : Wire.Reader α) : Read α := fun c =>
  (r c).mapError (.wire c.pos ·)

def block : Read (List UInt8) := do
  let size ← read Wire.uleb
  return (← read (Wire.take size)).bytes

/-- DWARF 5 Table 7.29 and DWARF 4 Figure 40. Factoring is performed exactly
once for data operands. The interpreter factors code advances. -/
def instruction (e : Wire.Endian) (w : Width) (factor : Int) : Read Instr := do
  let pos := (← get).pos
  let op ← read (Wire.uint e 1)
  let u := read Wire.uleb
  let unsigned : Read Int := do return Int.ofNat (← u) * factor
  let signed : Read Int := do return (← read Wire.sleb) * factor
  if 0xc0 ≤ op then return .restore (op - 0xc0)
  if 0x80 ≤ op then return .edit (.column (op - 0x80) (.offset (← unsigned)))
  if 0x40 ≤ op then return .advance (op - 0x40)
  match op with
  | 0x00 => return .edit .nop
  | 0x01 => return .setLoc (← read (Wire.address e w.bytes))
  | 0x02 => return .advance (← read (Wire.uint e 1))
  | 0x03 => return .advance (← read (Wire.uint e 2))
  | 0x04 => return .advance (← read (Wire.uint e 4))
  | 0x05 => return .edit (.column (← u) (.offset (← unsigned)))
  | 0x06 => return .restore (← u)
  | 0x07 => return .edit (.column (← u) .undefined)
  | 0x08 => return .edit (.column (← u) .sameValue)
  | 0x09 => return .edit (.column (← u) (.register (← u)))
  | 0x0a => return .rememberState
  | 0x0b => return .restoreState
  | 0x0c => return .edit (.cfa (.base (← u) (Int.ofNat (← u))))
  | 0x0d => return .edit (.cfaRegister (← u))
  | 0x0e => return .edit (.cfaOffset (Int.ofNat (← u)))
  | 0x0f => return .edit (.cfa (.expression (← block)))
  | 0x10 => return .edit (.column (← u) (.expression (← block)))
  | 0x11 => return .edit (.column (← u) (.offset (← signed)))
  | 0x12 => return .edit (.cfa (.base (← u) (← signed)))
  | 0x13 => return .edit (.cfaOffset (← signed))
  | 0x14 => return .edit (.column (← u) (.valOffset (← unsigned)))
  | 0x15 => return .edit (.column (← u) (.valOffset (← signed)))
  | 0x16 => return .edit (.column (← u) (.valExpression (← block)))
  | _ => throw (.unsupportedOpcode pos op)

/-- Every item must consume bytes. Exhaustion before the end of the bounded
cursor is an error even if the already decoded prefix would suffice. -/
def stream {α : Type} (item : Read α) (c : Wire.Cursor) : Except DecodeError (List α) :=
  loop c.remaining c []
where
  loop (fuel : Nat) (c : Wire.Cursor) (acc : List α) : Except DecodeError (List α) :=
    if c.pos = c.limit then .ok acc.reverse
    else match fuel with
      | 0 => .error (.exhausted c.pos)
      | n + 1 => do
        let (x, rest) ← item c
        loop n rest (x :: acc)

structure Entry where
  start : Nat
  ciePointer : Option Nat
  body : Wire.Cursor

/-- The pointer in an FDE is absolute within the section. Only the all-ones
identifier of the entry's own format denotes a CIE. -/
def entry (e : Wire.Endian) : Read Entry := fun c =>
  match Wire.contribution e c with
  | .error err => .error (.wire c.pos err)
  | .ok ((fmt, payload), rest) =>
    match Wire.offset e fmt .frame payload with
    | .error err => .error (.wire payload.pos err)
    | .ok (id, body) =>
      let ptr := if id.value = 256 ^ fmt.offsetSize - 1 then none else some id.value
      .ok (⟨c.pos, ptr, body⟩, rest)

/-- Exact split after the initial length. The identifier is characterized by
its bytes and width. The remaining body stays within this contribution. -/
def EntrySpan (e : Wire.Endian) (c : Wire.Cursor) (item : Entry) (rest : Wire.Cursor) : Prop :=
  ∃ fmt n afterLength payload id,
    Wire.initialLength e c = .ok ((fmt, n), afterLength) ∧
    Wire.Partition afterLength payload rest n ∧
    Wire.Field e fmt.offsetSize payload id item.body ∧ item.start = c.pos ∧
    item.ciePointer = (if id = 256 ^ fmt.offsetSize - 1 then none else some id)

/-- A sequence of exact contribution splits reaching the section boundary. -/
inductive Spans (e : Wire.Endian) : Wire.Cursor → List Entry → Prop where
  | done {c : Wire.Cursor} (atEnd : c.pos = c.limit) : Spans e c []
  | next {c rest : Wire.Cursor} {item : Entry} {items : List Entry}
      (head : EntrySpan e c item rest) (tail : Spans e rest items) :
      Spans e c (item :: items)

def aligned (item : Entry) (w : Width) : Except DecodeError Unit :=
  if item.start % w.bytes = 0 ∧ item.body.limit % w.bytes = 0 then .ok ()
  else .error (.misaligned item.start)

/-- The width in a version-4 CIE is always authoritative. A caller must opt
in and provide the missing width for legacy version-1 and version-3 headers. -/
def common (e : Wire.Endian) (legacyWidth : Option Width) (item : Entry) :
    Except DecodeError Cie := do
  let byte := read (Wire.uint e 1)
  let (version, c) ← byte item.body
  let legacy ← match version, legacyWidth with
    | 4, _ => pure none
    | 1, some w | 3, some w => pure (some w)
    | _, _ => throw (.unsupportedVersion item.start version)
  let (aug, c) ← byte c
  if aug != 0 then throw (.unsupportedAugmentation item.start)
  let (width, c) ← match legacy with
    | some w => pure (w, c)
    | none => do
      let (size, c) ← byte c
      let width ← match size with
        | 4 => pure Width.w32
        | 8 => pure Width.w64
        | _ => throw (.unsupportedAddressSize item.start size)
      let (segment, c) ← byte c
      if segment != 0 then throw (.unsupportedSegment item.start)
      pure (width, c)
  aligned item width
  let (code, c) ← read Wire.uleb c
  let (data, c) ← read Wire.sleb c
  let (ret, c) ← if version = 1 then byte c else read Wire.uleb c
  let ops ← stream (instruction e width data) c
  let initial ← ops.mapM fun op =>
    match op with
    | .edit edit => pure edit
    | _ => throw (.unsupportedInitialInstruction item.start)
  let cie : Cie := ⟨width, code, data, ret, initial⟩
  let _ ← cie.initialize.mapError (.program item.start ·)
  return cie

def fields (e : Wire.Endian) (item : Entry) (cie : Cie) :
    Except DecodeError (Nat × Nat × List Instr) := do
  aligned item cie.width
  let address := read (Wire.address e cie.width.bytes)
  let (start, c) ← address item.body
  let (size, c) ← address c
  let ops ← stream (instruction e cie.width cie.dataAlignment) c
  return (start, size, ops)

def link (e : Wire.Endian) (cies : List (Nat × Cie)) (item : Entry) (ptr : Nat) :
    Except DecodeError Description :=
  match cies.filter (fun p => p.1 == ptr) with
  | [(_, cie)] =>
    (fields e item cie).bind fun (start, size, ops) =>
      let f : Fde := ⟨cie, start, size, ops⟩
      match f.compile with
      | .error err => .error (.program item.start err)
      | .ok rs => .ok ⟨item.start, ptr, f, rs⟩
  | _ => .error (.badCiePointer item.start ptr)

def describe (e : Wire.Endian) (cies : List (Nat × Cie)) :
    List Entry → Except DecodeError (List Description)
  | [] => .ok []
  | item :: rest =>
    match item.ciePointer with
    | none => describe e cies rest
    | some ptr => (link e cies item ptr).bind fun d => (describe e cies rest).map (d :: ·)

def catalog (e : Wire.Endian) (legacyWidth : Option Width) (items : List Entry) :
    Except DecodeError (List (Nat × Cie)) :=
  (items.filter (·.ciePointer.isNone)).mapM fun item =>
    (common e legacyWidth item).map fun cie => (item.start, cie)

end Decode

/-- Read all entries before resolving any CIE pointers. Input must be the
contents of `.debug_frame`, with relocations already applied. -/
def decodeFrame (e : Wire.Endian) (bytes : ByteArray) (legacyWidth : Option Width := none) :
    Except DecodeError DebugFrame :=
  (Decode.stream (Decode.entry e) (.ofBytes bytes)).bind fun items =>
    (Decode.catalog e legacyWidth items).bind fun cies =>
      (Decode.describe e cies items).map fun ds => ⟨cies, ds⟩

end Silmaril.Dwarf.Frame
