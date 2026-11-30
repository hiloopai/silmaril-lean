module

public import Silmaril.Servers.Redis.Data.Defs

@[expose] public section

namespace Silmaril.Servers.Redis.Data.PackedBitfields

/-- A byte string is indexed from the most significant bit of its first byte.
Missing bytes contribute zero bits. -/
def readBit (bytes : Bytes) (offset : Nat) : Bool :=
  (bytes[offset / 8]?.getD 0).toBitVec.getLsbD (7 - offset % 8)

/-- Overwrite one bit of a previously allocated byte string. -/
def writeBit (bytes : Bytes) (offset : Nat) (value : Bool) : Bytes :=
  let index := offset / 8
  let old := (bytes[index]?.getD 0).toBitVec
  let mask := BitVec.twoPow 8 (7 - offset % 8)
  bytes.set index (UInt8.ofBitVec (if value then old ||| mask else old &&& ~~~mask))

def readRaw (bytes : Bytes) (offset : Nat) : (width : Nat) → BitVec width
  | 0 => 0
  | width + 1 => BitVec.cons (readBit bytes offset) (readRaw bytes (offset + 1) width)

/-- The source function is indexed by absolute bit offset. -/
def writeBits (bytes : Bytes) (offset : Nat) (source : Nat → Bool) : Nat → Bytes
  | 0 => bytes
  | width + 1 => writeBits (writeBit bytes offset (source offset)) (offset + 1) source width

def writeRaw (bytes : Bytes) (offset : Nat) {width : Nat} (value : BitVec width) : Bytes :=
  writeBits bytes offset (fun bit => value.getMsbD (bit - offset)) width

/-- Decoded type before the Redis width check. -/
structure Encoding where
  signed : Bool
  width : Nat
  deriving DecidableEq, Repr

def Encoding.lower (encoding : Encoding) : Int :=
  if encoding.signed then -(2 ^ (encoding.width - 1)) else 0

def Encoding.span (encoding : Encoding) : Int := 2 ^ encoding.width

def Encoding.Fits (encoding : Encoding) (value : Int) : Prop :=
  encoding.lower ≤ value ∧ value < encoding.lower + encoding.span

instance (encoding : Encoding) (value : Int) : Decidable (encoding.Fits value) := by
  unfold Encoding.Fits
  infer_instance

inductive Offset where
  | bit (value : Int)
  | index (value : Int)
  | invalid
  deriving DecidableEq, Repr

inductive Overflow where
  | wrap
  | sat
  | fail
  deriving DecidableEq, Repr

/-- Grouped suboperations after token classification. Missing operand values
represent failed lexical decoding. A malformed operation or group arity is a
syntax error at its position in the list. -/
inductive Op where
  | get (encoding : Option Encoding) (offset : Offset)
  | set (encoding : Option Encoding) (offset : Offset) (value : Option Int)
  | incrby (encoding : Option Encoding) (offset : Offset) (increment : Option Int)
  | overflow (mode : Option Overflow)
  | syntaxError
  deriving DecidableEq, Repr

inductive Command where
  | bitfield (key : Key) (ops : List Op)
  | bitfieldRo (key : Key) (ops : List Op)
  deriving DecidableEq, Repr

inductive Error where
  | data (reason : Data.Error)
  | syntax
  | invalidOverflow
  | invalidEncoding
  | invalidOffset
  | readOnly
  deriving DecidableEq, Repr

abbrev Response := Except Error Reply

/-- Resolved bit coordinates. The command preparation pass checks width and
starting offset. The raw bit operations also apply to other widths. -/
structure Field where
  encoding : Encoding
  offset : Nat
  deriving DecidableEq, Repr

def Field.read (field : Field) (bytes : Bytes) : Int :=
  let raw := readRaw bytes field.offset field.encoding.width
  if field.encoding.signed then raw.toInt else raw.toNat

def Field.write (field : Field) (bytes : Bytes) (value : Int) : Bytes :=
  writeRaw bytes field.offset (BitVec.ofInt field.encoding.width value)

def Field.byteExtent (field : Field) : Nat :=
  (field.offset + field.encoding.width - 1) / 8 + 1

/-- Validate the start byte against the bulk limit. The field can extend past
that limit because Redis applies this test to the starting offset only. -/
def checkField (limits : Limits) (encoding : Option Encoding) (offset : Offset) :
    Except Error Field := do
  let some encoding := encoding | throw .invalidEncoding
  if encoding.width == 0 || (if encoding.signed then 64 else 63) < encoding.width then
    throw .invalidEncoding
  let bit : Int ← match offset with
    | .bit value => pure value
    | .index value => pure (value * encoding.width)
    | .invalid => throw .invalidOffset
  if bit < 0 || 2 ^ 63 ≤ bit || limits.maxBulkLen ≤ bit.toNat / 8 then
    throw .invalidOffset
  return ⟨encoding, bit.toNat⟩

inductive Mutation where
  | set (value : Int)
  | incrby (increment : Int)
  deriving DecidableEq, Repr

inductive PreparedOp where
  | get (field : Field)
  | mutate (field : Field) (mode : Overflow) (mutation : Mutation)
  deriving DecidableEq, Repr

def checkOperand (value : Option Int) : Except Error Int := do
  let some value := value | throw (.data .invalidInteger)
  (checkInteger value).mapError .data
  return value

/-- Validate every group in argument order before lookup. Each mutation
captures the mode in effect at its position. Mode changes have no reply slot. -/
def prepareOps (limits : Limits) (mode : Overflow) :
    List Op → Except Error (List PreparedOp)
  | [] => .ok []
  | .get encoding offset :: ops => do
    let field ← checkField limits encoding offset
    return .get field :: (← prepareOps limits mode ops)
  | .set encoding offset value :: ops => do
    let field ← checkField limits encoding offset
    let value ← checkOperand value
    return .mutate field mode (.set value) :: (← prepareOps limits mode ops)
  | .incrby encoding offset increment :: ops => do
    let field ← checkField limits encoding offset
    let increment ← checkOperand increment
    return .mutate field mode (.incrby increment) :: (← prepareOps limits mode ops)
  | .overflow (some next) :: ops => prepareOps limits next ops
  | .overflow none :: _ => .error .invalidOverflow
  | .syntaxError :: _ => .error .syntax

/-- Maximum extent of all requested writes, including writes that may later fail. -/
def writeExtent : List PreparedOp → Nat
  | [] => 0
  | .get _ :: ops => writeExtent ops
  | .mutate field _ _ :: ops => max field.byteExtent (writeExtent ops)

def grow (bytes : Bytes) (extent : Nat) : Bytes :=
  if bytes.length < extent then bytes ++ List.replicate (extent - bytes.length) 0 else bytes

def resolveOverflow (encoding : Encoding) (mode : Overflow) (value : Int) (satHigh : Bool) :
    Option Int :=
  if encoding.Fits value then some value
  else match mode with
    | .wrap => some ((value - encoding.lower) % encoding.span + encoding.lower)
    | .sat =>
      some (if value < encoding.lower && !satHigh then encoding.lower
        else encoding.lower + encoding.span - 1)
    | .fail => none

/-- Unsigned SET first casts the operand to uint64_t, so a negative operand
overflows high. For signed SET below width 64 the pinned C handler tests the
wrapped int64_t difference (upper - value) before checking the lower bound.
A sufficiently negative SET therefore also saturates high. INCRBY starts
from a representable field value and saturates in the direction of the sum. -/
def mutationResult (encoding : Encoding) (mode : Overflow) (mutation : Mutation) (old : Int) :
    Option Int :=
  match mutation with
  | .set value =>
    let upper := encoding.lower + encoding.span - 1
    let satHigh := encoding.signed && encoding.width < 64 && 2 ^ 63 ≤ upper - value
    let operand := if encoding.signed then value else value % (2 ^ 64)
    resolveOverflow encoding mode operand satHigh
  | .incrby increment => resolveOverflow encoding mode (old + increment) false

def applyOp (bytes : Bytes) : PreparedOp → Reply × Bytes
  | .get field => (.integer (field.read bytes), bytes)
  | .mutate field mode mutation =>
    let old := field.read bytes
    match mutationResult field.encoding mode mutation old with
    | none => (.null, bytes)
    | some value =>
      let reply := match mutation with
        | .set _ => old
        | .incrby _ => value
      (.integer reply, field.write bytes value)

def runOps (bytes : Bytes) : List PreparedOp → List Reply × Bytes
  | [] => ([], bytes)
  | op :: ops =>
    let (reply, next) := applyOp bytes op
    let (replies, final) := runOps next ops
    (reply :: replies, final)

def execute (limits : Limits) (store : Store) (command : Command) :
    Except Error (Reply × Store) :=
  let (key, ops, readOnly) := match command with
    | .bitfield key ops => (key, ops, false)
    | .bitfieldRo key ops => (key, ops, true)
  match prepareOps limits .wrap ops with
  | .error reason => .error reason
  | .ok prepared =>
    let extent := writeExtent prepared
    if readOnly && extent != 0 then .error .readOnly
    else
      match store.getString key with
      | .error reason => .error (.data reason)
      | .ok old =>
        let (replies, bytes) := runOps (grow (old.getD []) extent) prepared
        .ok (.array replies, if extent = 0 then store else store.setString key bytes)

/-- Handler errors and array slots are separate outcomes. String growth happens
before the first slot executes. The store retains the original type and bytes
when preparation or lookup rejects the command. -/
def step (limits : Limits) (store : Store) (command : Command) : Response × Store :=
  match execute limits store command with
  | .ok (reply, next) => (.ok reply, next)
  | .error reason => (.error reason, store)

def atomic (limits : Limits) : State.Atomic Store Command Response :=
  State.Atomic.ofFun (step limits)

end Silmaril.Servers.Redis.Data.PackedBitfields
