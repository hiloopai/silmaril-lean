module

public import Silmaril.Dwarf.Frame.Expression.Defs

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
  | expression (instructionOffset : Nat) (cause : Expression.Fault)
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

/-- Decode one complete instruction, including the length of any expression.
The raw grammar treats block contents as opaque. -/
def rawInstruction (e : Wire.Endian) (w : Width) (factor : Int) : Read Instr := fun c =>
  Grammar.field DecodeError.wire (Wire.uint e 1) (fun code mid =>
    match Grammar.opcode w factor code with
    | none => .error (.unsupportedOpcode c.pos code)
    | some pattern => pattern.read DecodeError.wire e mid) c

/-- Check expressions before returning the instruction, even when its rule
will be overwritten or its column will never be requested. -/
def instruction (e : Wire.Endian) (w : Width) (factor : Int) : Read Instr := fun c =>
  (rawInstruction e w factor c).bind fun (op, rest) =>
    match Expression.operand op with
    | none => .ok (op, rest)
    | some (depth, bs) =>
      match Expression.check e w depth bs with
      | .error why => .error (.expression c.pos why)
      | .ok () => .ok (op, rest)

/-- Exact instruction grammar from a cursor to the end of its contribution. -/
inductive ProgramBytes (e : Wire.Endian) (w : Width) (factor : Int) :
    Wire.Cursor → List Instr → Prop where
  | done {c : Wire.Cursor} (atEnd : c.pos = c.limit) : ProgramBytes e w factor c []
  | next {c rest : Wire.Cursor} {op : Instr} {ops : List Instr}
      (head : Grammar.Encodes e w factor c op rest)
      (allowed : Expression.Allowed e w op)
      (tail : ProgramBytes e w factor rest ops) : ProgramBytes e w factor c (op :: ops)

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

/-- Legacy headers omit these two bytes. A version-4 header always
reads them, even when legacy compatibility is enabled. -/
def addressLayout (e : Wire.Endian) (start : Nat) (legacy : Option Width) :
    Read Width := fun c =>
  match legacy with
  | some w => .ok (w, c)
  | none =>
    Grammar.field DecodeError.wire (Wire.uint e 1) (fun size mid =>
      let segment (w : Width) :=
        Grammar.field DecodeError.wire (Wire.uint e 1) (fun n rest =>
          if n = 0 then .ok (w, rest) else .error (.unsupportedSegment start)) mid
      match size with
      | 4 => segment .w32
      | 8 => segment .w64
      | _ => .error (.unsupportedAddressSize start size)) c

/-- Select a layout before reading the augmentation and address fields. -/
def headerLayout (e : Wire.Endian) (start version : Nat) (legacy : Option Width) :
    Read Width := fun c =>
  let layout (useLegacy : Option Width) :=
    Grammar.field DecodeError.wire (Wire.uint e 1) (fun aug mid =>
      if aug = 0 then addressLayout e start useLegacy mid
      else .error (.unsupportedAugmentation start)) c
  match version, legacy with
  | 4, _ => layout none
  | 1, some w | 3, some w => layout (some w)
  | _, _ => .error (.unsupportedVersion start version)

/-- The width in a version-4 CIE is always authoritative. A caller must opt
in and provide the missing width for legacy version-1 and version-3 headers. -/
def commonHeader (e : Wire.Endian) (legacyWidth : Option Width) (item : Entry) :
    Except DecodeError ((Width × Nat × Int × Nat) × Wire.Cursor) := do
  let (version, c) ← read (Wire.uint e 1) item.body
  let (width, c) ← headerLayout e item.start version legacyWidth c
  aligned item width
  let (code, c) ← read Wire.uleb c
  let (data, c) ← read Wire.sleb c
  let (ret, c) ← read (if version = 1 then Wire.uint e 1 else Wire.uleb) c
  return ((width, code, data, ret), c)

def initialEdit (pos : Nat) : Instr → Except DecodeError Edit
  | .edit edit => .ok edit
  | _ => .error (.unsupportedInitialInstruction pos)

/-- Interpret the complete instruction stream after the versioned CIE header. -/
def common (e : Wire.Endian) (legacyWidth : Option Width) (item : Entry) :
    Except DecodeError Cie :=
  (commonHeader e legacyWidth item).bind fun ((width, code, data, ret), c) =>
    (stream (instruction e width data) c).bind fun ops =>
      (ops.mapM (initialEdit item.start)).bind fun initial =>
        let cie : Cie := ⟨width, code, data, ret, initial⟩
        (cie.initialize.mapError (.program item.start ·)).map fun _ => cie

def fields (e : Wire.Endian) (item : Entry) (cie : Cie) :
    Except DecodeError (Nat × Nat × List Instr) :=
  (aligned item cie.width).bind fun _ =>
    let address := Wire.address e cie.width.bytes
    Grammar.field DecodeError.wire address (fun start mid =>
      Grammar.field DecodeError.wire address (fun size c =>
        (stream (instruction e cie.width cie.dataAlignment) c).map fun ops =>
          (start, size, ops)) mid) item.body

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

/-- The exact CIE instruction grammar after the versioned header. -/
def CommonBytes (e : Wire.Endian) (legacy : Option Width) (item : Entry) (cie : Cie) : Prop :=
  ∃ c, commonHeader e legacy item =
      .ok ((cie.width, cie.codeAlignment, cie.dataAlignment, cie.returnReg), c) ∧
    ProgramBytes e cie.width cie.dataAlignment c (cie.initial.map Instr.edit) ∧
    ∃ init, cie.initialize = .ok init

/-- Two target-sized fields followed by the FDE program. The CIE supplies
the target size and data alignment factor. -/
def FrameBytes (e : Wire.Endian) (item : Entry) (f : Fde) : Prop :=
  item.start % f.cie.width.bytes = 0 ∧ item.body.limit % f.cie.width.bytes = 0 ∧
  ∃ mid c, Wire.Field e f.cie.width.bytes item.body f.start mid ∧
    Wire.Field e f.cie.width.bytes mid f.size c ∧
    ProgramBytes e f.cie.width f.cie.dataAlignment c f.program

end Decode

/-- Entry witnesses for both sets of programs, including unreferenced CIEs. -/
def DebugFrame.ProgramOrigins (s : DebugFrame) (e : Wire.Endian) (legacy : Option Width)
    (items : List Decode.Entry) : Prop :=
  (∀ p ∈ s.cies, ∃ i ∈ items, i.start = p.1 ∧ i.ciePointer = none ∧
    Decode.CommonBytes e legacy i p.2) ∧
  (∀ d ∈ s.descriptions, ∃ i ∈ items, i.start = d.offset ∧ i.ciePointer = some d.cieOffset ∧
    Decode.FrameBytes e i d.fde)

/-- Read all entries before resolving any CIE pointers. Input must be the
contents of `.debug_frame`, with relocations already applied. -/
def decodeFrame (e : Wire.Endian) (bytes : ByteArray) (legacyWidth : Option Width := none) :
    Except DecodeError DebugFrame :=
  (Decode.stream (Decode.entry e) (.ofBytes bytes)).bind fun items =>
    (Decode.catalog e legacyWidth items).bind fun cies =>
      (Decode.describe e cies items).map fun ds => ⟨cies, ds⟩

end Silmaril.Dwarf.Frame
