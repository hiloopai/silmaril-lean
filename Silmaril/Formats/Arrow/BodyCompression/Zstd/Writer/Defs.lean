module

public import Silmaril.Formats.Arrow.BodyCompression.Defs
public import Silmaril.Formats.Arrow.Writer.Defs

/-! Bounded Arrow BUFFER/ZSTD emission with a single raw or RLE block per
dictionary-free frame. Empty and literal descriptors have no Zstd frame. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer

structure Limits where
  body : BodyCompression.Limits := {}
  work : Nat := 128 * 1024 * 1024
  deriving Repr

inductive Input where
  | empty
  | literal (bytes : KBytes)
  | raw (bytes : KBytes)
  | run (byte : UInt8) (count : Nat)

inductive InputError where
  | emptyPayload
  | runTooShort
  | blockSize
  | signedWidth
  | source
  deriving DecidableEq, Repr

inductive Resource where
  | descriptors | bodyBytes | expandedBytes | compressedBytes | bufferBytes | window | blocks | work
  deriving DecidableEq, Repr

inductive Error where
  | input (ordinal : Nat) (cause : InputError)
  | limit (ordinal : Nat) (resource : Resource) (charged available : Nat)
  | readback (cause : BodyCompression.Error)
  | readbackMismatch
  deriving DecidableEq, Repr

structure Body where
  descriptors : List Buffer
  bytes : KBytes

def Input.logicalSize : Input → Nat
  | .empty => 0
  | .literal bytes | .raw bytes => bytes.len
  | .run _ count => count

def Input.logicalBytes : Input → List UInt8
  | .empty => []
  | .literal bytes | .raw bytes => bytes.toList
  | .run byte count => List.replicate count byte

def Input.encoding : Input → Encoding
  | .empty => .empty
  | .literal _ => .literal
  | .raw bytes => .zstd bytes.len
  | .run _ count => .zstd count

namespace Internal

/-- Descriptor 0xa0 selects one segment and a four-byte content size.
The last-block bit is set and the block size is the regenerated length. -/
def frameBytes (size : Nat) (rle : Bool) (payload : List UInt8) : List UInt8 :=
  Compression.Zstd.magic ++ [0xa0] ++ KBytes.unpack 4 size ++
    KBytes.unpack 3 (8 * size + if rle then 3 else 1) ++ payload

def frameSize : Input → Nat
  | .empty | .literal _ => 0
  | .raw bytes => 12 + bytes.len
  | .run _ _ => 13

def wireSize : Input → Nat
  | .empty => 0
  | .literal bytes => 8 + bytes.len
  | input => 8 + frameSize input

def piece (input : Input) : KBytes :=
  let bytes := match input with
    | .empty => []
    | .literal bytes => KBytes.unpack 8 (2^64 - 1) ++ bytes.toList
    | .raw bytes => KBytes.unpack 8 bytes.len ++ frameBytes bytes.len false bytes.toList
    | .run byte count => KBytes.unpack 8 count ++ frameBytes count true [byte]
  BodyCompression.Internal.pack bytes

structure Charge where
  physical : Nat := 0
  expanded : Nat := 0
  compressed : Nat := 0
  blocks : Nat := 0
  work : Nat := 0

def checkLimit (index : Nat) (kind : Resource) (charged available : Nat) : Except Error Unit :=
  if available < charged then .error (.limit index kind charged available) else .ok ()

def checkShape (index : Nat) (input : Input) : Except Error Unit := do
  match input with
  | .empty => pure ()
  | .literal bytes =>
    if bytes.len == 0 then throw (.input index .emptyPayload)
  | .raw bytes =>
    if bytes.len == 0 then throw (.input index .emptyPayload)
    if 131072 < bytes.len then throw (.input index .blockSize)
  | .run _ count =>
    if count ≤ 13 then throw (.input index .runTooShort)
    if 131072 < count then throw (.input index .blockSize)

def checkSource (index : Nat) (input : Input) : Except Error Unit := do
  match input with
  | .literal bytes | .raw bytes =>
    if !BodyCompression.Internal.compactSource 32 bytes || !bytes.wf then throw (.input index .source)
  | _ => pure ()

/-- Charge cached lengths before inspecting a source tree or constructing a
piece. Each frame contributes one block and zero history and entropy work. -/
def measure (limits : Limits) (index : Nat) (used : Charge) : List Input → Except Error Charge
  | [] => .ok used
  | input :: rest => do
    checkLimit index .descriptors (index + 1) (descriptorCap limits.body)
    checkShape index input
    let size := wireSize input
    let physical := size + Arrow.Writer.padding size
    let expanded := input.logicalSize
    let compressed := frameSize input
    let blocks := if compressed = 0 then 0 else 1
    let next : Charge := ⟨used.physical + physical, used.expanded + expanded,
      used.compressed + compressed, used.blocks + blocks, used.work + 1 + physical + expanded + compressed⟩
    if expanded ≥ 2^63 || next.physical ≥ 2^63 then throw (.input index .signedWidth)
    checkLimit index .bodyBytes next.physical limits.body.observation.ipc.bodyBytes
    checkLimit index .bufferBytes (compressed + expanded) limits.body.bufferBytes
    checkLimit index .expandedBytes next.expanded limits.body.expandedBytes
    checkLimit index .compressedBytes next.compressed limits.body.compressedBytes
    checkLimit index .blocks next.blocks limits.body.blocks
    if blocks ≠ 0 then checkLimit index .window expanded limits.body.zstdWindow
    checkLimit index .work next.work limits.work
    checkSource index input
    measure limits (index + 1) next rest

def preflight (limits : Limits) (inputs : List Input) : Except Error Unit :=
  (measure limits 0 {} inputs).map fun _ => ()

def assemble (inputs : List Input) : Body :=
  let (descriptors, bytes) := Arrow.Writer.packBuffers 0 (inputs.map piece)
  ⟨descriptors, BodyCompression.Internal.pack bytes.toList⟩

end Internal

/-- Successful emission has a canonical aligned layout and is accepted by
the public expander with the intended encoding and exact logical bytes. -/
structure Readback (limits : Limits) (inputs : List Input) (body : Body) : Prop where
  admitted : Internal.preflight limits inputs = .ok ()
  canonical : body = Internal.assemble inputs
  expanded : ∃ buffers,
    BodyCompression.readBuffers limits.body body.bytes.len body.bytes body.descriptors = .ok buffers ∧
      buffers.map (fun buffer => (buffer.plan.encoding, buffer.bytes.toList)) =
        inputs.map (fun input => (input.encoding, input.logicalBytes))

namespace Internal

def emitChecked (limits : Limits) (inputs : List Input) :
    Except Error {body : Body // Readback limits inputs body} :=
  match admitted : preflight limits inputs with
  | .error cause => .error cause
  | .ok () =>
    let body := assemble inputs
    match checked : BodyCompression.readBuffers limits.body body.bytes.len body.bytes body.descriptors with
    | .error cause => .error (.readback cause)
    | .ok buffers =>
      if exact : buffers.map (fun buffer => (buffer.plan.encoding, buffer.bytes.toList)) =
          inputs.map (fun input => (input.encoding, input.logicalBytes)) then
        .ok ⟨body, admitted, rfl, buffers, checked, exact⟩
      else .error .readbackMismatch

end Internal

/-- Emit aligned Arrow descriptors and verify the bounded body readback. -/
def emit (limits : Limits) (inputs : List Input) : Except Error Body :=
  (Internal.emitChecked limits inputs).map Subtype.val

end Silmaril.Formats.Arrow.BodyCompression.Zstd.Writer
