module

public import Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Defs
public import Silmaril.Formats.Compression.Lz4Frame.Multi.Defs
public import Silmaril.Formats.Compression.Lz4Frame.Linked.Defs

/-! Exact BUFFER/LZ4_FRAME bodies with one shared quota across descriptors. -/

@[expose] public section

namespace Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi

open Silmaril.Formats.Compression.Lz4Frame.Multi (CountedWire)

structure Quota where
  blocks : Nat := 4096
  work : Nat := 128 * 1024 * 1024
  deriving DecidableEq, Repr

def Quota.remaining (available used : Quota) : Quota :=
  ⟨available.blocks - used.blocks, available.work - used.work⟩

structure Limits where
  body : Lz4Frame.Limits := {}
  quota : Quota := {}
  deriving Repr

inductive Error where
  | body (cause : Lz4Frame.Error)
  | workLimit (index required available : Nat)
  | frame (index : Nat) (cause : Compression.Lz4Frame.Multi.Error)
  | linkedFrame (index : Nat) (cause : Compression.Lz4Frame.Linked.Error)
  deriving DecidableEq, Repr

structure Expanded where
  plan : Plan
  bytes : KBytes
  blocks : Nat

def Expanded.charge (buffer : Expanded) : Quota :=
  ⟨buffer.blocks, buffer.plan.compressedLength + buffer.plan.expandedLength + buffer.blocks⟩

def totalCharge (buffers : List Expanded) : Quota :=
  ⟨(buffers.map (·.charge.blocks)).sum, (buffers.map (·.charge.work)).sum⟩

def boundsFor (body : Lz4Frame.Limits) (available : Quota) (plan : Plan) :
    Compression.Lz4Frame.Multi.Bounds :=
  ⟨frameBounds body plan.wire plan.expandedLength, available.blocks, available.work⟩

/-- Physical spans describe the input body. The logical bytes are separate. -/
def BufferWire (limits : Lz4Frame.Limits) (body : KBytes) (buffer : Expanded) : Prop :=
  let plan := buffer.plan
  let input := ((body.toList.drop (plan.wire.offset + 8)).take (plan.wire.length - 8))
  plan.lengthPrefix.Wire body plan.wire ∧ buffer.bytes.wf = true ∧
    buffer.bytes.len = plan.expandedLength ∧
    match plan.lengthPrefix with
    | .empty => buffer.blocks = 0 ∧ buffer.bytes.toList = []
    | .literal => buffer.blocks = 0 ∧ buffer.bytes.toList = input
    | .compressed _ => ∃ available, CountedWire (boundsFor limits available plan) input buffer.blocks
        buffer.bytes.toList

structure BodyWire (limits : Limits) (declared : Nat) (body : KBytes)
    (wires : List Buffer) (buffers : List Expanded) : Prop where
  physical : PreparedWire limits.body declared body wires (buffers.map Expanded.plan)
  exact : ∀ buffer ∈ buffers, BufferWire limits.body body buffer
  blocks : (totalCharge buffers).blocks ≤ limits.quota.blocks
  work : (totalCharge buffers).work ≤ limits.quota.work

namespace Internal

def linkedPayload (payload : KBytes) : Bool :=
  match payload.toList.drop 4 with
  | flags :: _ => Compression.Lz4Frame.Linked.linkedFlagsValid flags
  | _ => false

def expandOne (limits : Lz4Frame.Limits) (body : KBytes) (index : Nat) (available : Quota)
    (plan : Plan) : Except Error Expanded :=
  let work := plan.compressedLength + plan.expandedLength
  if available.work < work then .error (.workLimit index work available.work)
  else match plan.lengthPrefix with
    | .empty => .ok ⟨plan, KBytes.empty, 0⟩
    | .literal => .ok ⟨plan, payload body plan.wire, 0⟩
    | .compressed _ => do
      let (count, bytes) ←
        (Compression.Lz4Frame.Multi.decodeCounted (boundsFor limits available plan)
          (payload body plan.wire).toList).mapError (.frame index)
      return ⟨plan, BodyCompression.Internal.pack bytes, count⟩

def expand (limits : Lz4Frame.Limits) (body : KBytes) :
    Nat → Quota → List Plan → Except Error (List Expanded)
  | _, _, [] => .ok []
  | index, available, plan :: tail => do
    let buffer ← expandOne limits body index available plan
    let buffers ← expand limits body (index + 1) (available.remaining buffer.charge) tail
    return buffer :: buffers

def expandLinked (limits : Lz4Frame.Limits) (body : KBytes) :
    Nat → Quota → List Plan → Except Error (List Expanded)
  | _, _, [] => .ok []
  | index, available, plan :: tail => do
    let work := plan.compressedLength + plan.expandedLength
    if available.work < work then throw (.workLimit index work available.work)
    let buffer ← match plan.lengthPrefix with
      | .empty => .ok ⟨plan, KBytes.empty, 0⟩
      | .literal => .ok ⟨plan, payload body plan.wire, 0⟩
      | .compressed _ =>
        let source := payload body plan.wire
        if linkedPayload source then
          let (count, bytes) ←
            (Compression.Lz4Frame.Linked.decodeCounted (boundsFor limits available plan)
              source.toList).mapError (.linkedFrame index)
          pure ⟨plan, BodyCompression.Internal.pack bytes, count⟩
        else
          let (count, bytes) ←
            (Compression.Lz4Frame.Multi.decodeCounted (boundsFor limits available plan)
              source.toList).mapError (.frame index)
          pure ⟨plan, BodyCompression.Internal.pack bytes, count⟩
    let buffers ← expandLinked limits body (index + 1) (available.remaining buffer.charge) tail
    return buffer :: buffers

end Internal

/-- Reuse the one-block profile's descriptor and byte preflight before
materializing any payload. Debit block and work quotas across the body. -/
def readBody (limits : Limits) (declared : Nat) (body : KBytes) (wires : List Buffer) :
    Except Error (List Expanded) := do
  let plans ← (Lz4Frame.Internal.prepare limits.body declared body wires).mapError .body
  Internal.expand limits.body body 0 limits.quota plans

/-- Opt-in variant that dispatches each compressed frame by its actual
independent or linked block flag. The original `readBody` remains the strict
independent profile. -/
def readBodyLinked (limits : Limits) (declared : Nat) (body : KBytes) (wires : List Buffer) :
    Except Error (List Expanded) := do
  let plans ← (Lz4Frame.Internal.prepare limits.body declared body wires).mapError .body
  Internal.expandLinked limits.body body 0 limits.quota plans

end Silmaril.Formats.Arrow.BodyCompression.Lz4Frame.Multi
