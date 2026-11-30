module

public import Silmaril.Formats.IonTimestamp.Binary.V1_0
public import Silmaril.Formats.IonTimestamp.Binary.V1_1

/-! # Bare binary Ion timestamp values

Callers supply the version in scope. Prefix parsing leaves every byte after
the value untouched. Version marker recognition is a separate operation.
-/

@[expose] public section

namespace Silmaril.Formats.IonTimestamp.Binary

open Silmaril.Formats.IonTimestamp.Binary.Internal

inductive Version where
  | v1_0 | v1_1
  deriving DecidableEq, Repr

/-- Read a binary version marker at a framing boundary. -/
def readVersionMarker? : Bytes → Option (Version × Bytes)
  | 0xE0 :: 0x01 :: 0x00 :: 0xEA :: rest => some (.v1_0, rest)
  | 0xE0 :: 0x01 :: 0x01 :: 0xEA :: rest => some (.v1_1, rest)
  | _ => none

/-- The framing result retains the entire bounded body for later interpretation. -/
inductive Frame where
  | null (version : Version)
  | v1_0 (extendedLength : Bool) (body : Bytes)
  | short (form : V1_1.ShortForm) (body : Bytes)
  | long (body : Bytes)
  deriving DecidableEq, Repr

/-- The exact consumed bytes include any padding in integer fields and unused bits. -/
structure Wire where
  frame : Frame
  bytes : Bytes
  deriving DecidableEq, Repr

def framing (version : Version) : Grammar UInt8 Frame := do
  let opcode ← .token
  match version with
  | .v1_0 =>
    if opcode == 0x6F then return .null .v1_0
    if opcode == 0x6E then
      let length ← varUInt
      Grammar.require (length ≥ 14)
      return .v1_0 true (← .take length)
    Grammar.require (opcode ≥ 0x62 && opcode ≤ 0x6D)
    return .v1_0 false (← .take (opcode.toNat % 16))
  | .v1_1 =>
    if opcode == 0x8F then
      let type ← .token
      Grammar.require (type == 0x05)
      return .null .v1_1
    if opcode == 0xF7 then
      let length ← flexUInt
      return .long (← .take length)
    let form ← Grammar.option (V1_1.ShortForm.ofOpcode? opcode)
    return .short form (← .take form.size)

def readWirePrefix? (version : Version) (input : Bytes) : Option (Wire × Bytes) :=
  ((framing version).run input).map fun (frame, rest) =>
    (⟨frame, input.take (input.length - rest.length)⟩, rest)

/-- Interpret a bounded frame. A framed payload may still be ill-formed. -/
def Frame.interpret? : Frame → Option Value
  | .null _ => some .null
  | .v1_0 _ body => do
    let raw ← V1_0.payload.exact body
    let fields ← raw.toUTC?
    (Timestamp.ofUTC? fields).map .timestamp
  | .short form body => do
    if body.length != form.size then none else
      let fields ← form.fields? body
      (Timestamp.ofLocal? fields).map .timestamp
  | .long body => do
    let fields ← (V1_1.longPayload body.length).exact body
    (Timestamp.ofLocal? fields).map .timestamp

def parsePrefix? (version : Version) (input : Bytes) : Option (Value × Bytes) :=
  ((framing version).run input).bind fun (frame, rest) =>
    frame.interpret?.map (·, rest)

def parse? (version : Version) (input : Bytes) : Option Value :=
  ((framing version).exact input).bind Frame.interpret?

/-- The body rules for each kind of frame. VarInt and FlexUInt grammars consume
their own fields, and the framed body is consumed in full. -/
def Frame.Interprets : Frame → Value → Prop
  | .null _, .null => True
  | .v1_0 _ body, .timestamp stamp =>
    ∃ raw, V1_0.payload.Matches body raw [] ∧ raw.Normalizes stamp.utc
  | .short form body, .timestamp stamp =>
    body.length = form.size ∧ ∃ fields, form.fields? body = some fields ∧ stamp.FromLocal fields
  | .long body, .timestamp stamp =>
    ∃ fields, (V1_1.longPayload body.length).Matches body fields [] ∧ stamp.FromLocal fields
  | _, _ => False

/-- A standalone value begins with a frame in the selected version. -/
def Parses (version : Version) (input : Bytes) (value : Value) (rest : Bytes) : Prop :=
  ∃ frame, (framing version).Matches input frame rest ∧ frame.Interprets value

end Silmaril.Formats.IonTimestamp.Binary
