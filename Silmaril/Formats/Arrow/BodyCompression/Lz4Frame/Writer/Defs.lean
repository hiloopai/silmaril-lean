module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
public import Silmaril.Formats.Arrow.Writer.Defs

/-! Emit bounded Arrow BUFFER/LZ4_FRAME bodies. Each compressed frame uses
the independent 64 KiB profile with either one stored block or one
distance-one match for a caller-supplied byte run. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer

structure Limits where
  body : Lz4Frame.Limits := {}
  work : Nat := 128 * 1024 * 1024
  deriving Repr

inductive Input where
  | empty
  | literal (bytes : KBytes)
  | stored (bytes : KBytes)
  | run (byte : UInt8) (count : Nat)

inductive InputError where
  | emptyPayload
  | runTooShort
  | blockSize
  | signedWidth
  | source
  deriving DecidableEq, Repr

inductive Resource where
  | descriptors | bodyBytes | expandedBytes | compressedBytes | bufferBytes | work
  deriving DecidableEq, Repr

inductive Error where
  | input (ordinal : Nat) (cause : InputError)
  | limit (ordinal : Nat) (resource : Resource) (charged available : Nat)
  | readback (cause : Lz4Frame.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

structure Body where
  descriptors : List Buffer
  bytes : KBytes

def Input.logicalSize : Input → Nat
  | .empty => 0
  | .literal bytes | .stored bytes => bytes.len
  | .run _ count => count

def Input.logicalBytes : Input → List UInt8
  | .empty => []
  | .literal bytes | .stored bytes => bytes.toList
  | .run byte count => List.replicate count byte

def Input.prefix : Input → LengthPrefix
  | .empty => .empty
  | .literal _ => .literal
  | .stored bytes => .compressed bytes.len
  | .run _ count => .compressed count

namespace Internal

open Compression.Lz4Frame (Header Block Frame headerChecksum blockMaximum)

def blockDescriptor : UInt8 := 0x40

def header : Header := ⟨0x60, blockDescriptor, [], headerChecksum [0x60, blockDescriptor]⟩

/-- Begin with one literal, extend it with a distance-one match, and leave
five final literals. A run of at least 13 bytes satisfies both tail rules. -/
def runBlock (byte : UInt8) (count : Nat) : List UInt8 :=
  let code := count - 10
  let extension := if code < 15 then [] else Compression.Lz4Raw.encodeExtension (code - 15)
  [UInt8.ofNat (0x10 + min 15 code), byte, 1, 0] ++ extension ++
    Compression.Lz4Raw.encodeLiteral (List.replicate 5 byte)

def runBlockSize (count : Nat) : Nat :=
  10 + if count < 25 then 0 else 1 + (count - 25) / 255

def frameBytes (payload : List UInt8) (stored : Bool) : List UInt8 :=
  let block : Block := ⟨KBytes.unpack 4 (payload.length + if stored then 2^31 else 0), payload, []⟩
  (Frame.mk header (some block) []).bytes

def frameSize : Input → Nat
  | .empty | .literal _ => 0
  | .stored bytes => 15 + bytes.len
  | .run _ count => 15 + runBlockSize count

def wireSize : Input → Nat
  | .empty => 0
  | .literal bytes => 8 + bytes.len
  | input => 8 + frameSize input

def piece (input : Input) : KBytes :=
  let bytes := match input with
    | .empty => []
    | .literal bytes => KBytes.unpack 8 (2^64 - 1) ++ bytes.toList
    | .stored bytes => KBytes.unpack 8 bytes.len ++ frameBytes bytes.toList true
    | .run byte count => KBytes.unpack 8 count ++ frameBytes (runBlock byte count) false
  BodyCompression.Internal.pack bytes

structure Charge where
  physical : Nat := 0
  expanded : Nat := 0
  compressed : Nat := 0
  work : Nat := 0

def checkLimit (index : Nat) (kind : Resource) (charged available : Nat) : Except Error Unit :=
  if available < charged then .error (.limit index kind charged available) else .ok ()

def checkShape (index : Nat) (input : Input) : Except Error Unit := do
  let maximum := blockMaximum blockDescriptor
  match input with
  | .empty => pure ()
  | .literal bytes =>
    if bytes.len == 0 then throw (.input index .emptyPayload)
  | .stored bytes =>
    if bytes.len == 0 then throw (.input index .emptyPayload)
    if maximum < bytes.len then throw (.input index .blockSize)
  | .run _ count =>
    if count < 13 then throw (.input index .runTooShort)
    if maximum < count || maximum < runBlockSize count then throw (.input index .blockSize)

def checkSource (index : Nat) (input : Input) : Except Error Unit := do
  match input with
  | .literal bytes | .stored bytes =>
    if !BodyCompression.Internal.compactSource 32 bytes || !bytes.wf then throw (.input index .source)
  | _ => pure ()

/-- Charge cached lengths before validating source trees or building any
piece, including the frame and prefix in the physical charge. -/
def measure (limits : Limits) (index : Nat) (used : Charge) : List Input → Except Error Charge
  | [] => .ok used
  | input :: rest => do
    checkLimit index .descriptors (index + 1) limits.body.buffers
    checkShape index input
    let size := wireSize input
    let physical := size + Arrow.Writer.padding size
    let expanded := input.logicalSize
    let compressed := frameSize input
    let next : Charge := ⟨used.physical + physical, used.expanded + expanded, used.compressed + compressed,
      used.work + 1 + physical + expanded + compressed⟩
    if expanded ≥ 2^63 || next.physical ≥ 2^63 then throw (.input index .signedWidth)
    checkLimit index .bodyBytes next.physical limits.body.bodyBytes
    checkLimit index .bufferBytes (compressed + expanded) limits.body.bufferBytes
    checkLimit index .expandedBytes next.expanded limits.body.expandedBytes
    checkLimit index .compressedBytes next.compressed limits.body.compressedBytes
    checkLimit index .work next.work limits.work
    checkSource index input
    measure limits (index + 1) next rest

def preflight (limits : Limits) (index : Nat) (used : Charge) (inputs : List Input) : Except Error Unit :=
  (measure limits index used inputs).map fun _ => ()

def assemble (inputs : List Input) : Body :=
  let (descriptors, bytes) := Arrow.Writer.packBuffers 0 (inputs.map piece)
  ⟨descriptors, BodyCompression.Internal.pack bytes.toList⟩

end Internal

/-- Successful emission uses the canonical packing and is accepted by the
public expander, with the intended length-prefix route and exact logical bytes. -/
structure Readback (limits : Limits) (inputs : List Input) (body : Body) : Prop where
  admitted : Internal.preflight limits 0 {} inputs = .ok ()
  canonical : body = Internal.assemble inputs
  expanded : ∃ buffers,
    Lz4Frame.readBody limits.body body.bytes.len body.bytes body.descriptors = .ok buffers ∧
    buffers.map (fun buffer => (buffer.plan.lengthPrefix, buffer.bytes.toList)) =
      inputs.map (fun input => (input.prefix, input.logicalBytes))

namespace Internal

def emitChecked (limits : Limits) (inputs : List Input) :
    Except Error {body : Body // Readback limits inputs body} :=
  match admitted : preflight limits 0 {} inputs with
  | .error cause => .error cause
  | .ok () =>
    let result := assemble inputs
    match checked : Lz4Frame.readBody limits.body result.bytes.len result.bytes result.descriptors with
    | .error cause => .error (.readback cause)
    | .ok buffers =>
      if exact : buffers.map (fun buffer => (buffer.plan.lengthPrefix, buffer.bytes.toList)) =
          inputs.map (fun input => (input.prefix, input.logicalBytes)) then
        .ok ⟨result, admitted, rfl, buffers, checked, exact⟩
      else .error .readbackMismatch

end Internal

/-- Emit aligned physical descriptors and an exact Arrow compressed body.
The bounded readback check uses the same decoder as Arrow streams and files. -/
def emit (limits : Limits) (inputs : List Input) : Except Error Body :=
  (Internal.emitChecked limits inputs).map Subtype.val

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Writer
