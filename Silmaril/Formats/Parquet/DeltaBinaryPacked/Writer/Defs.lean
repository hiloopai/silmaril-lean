module

public import Silmaril.Formats.Parquet.DeltaBinaryPacked.Defs
public import Batteries.Data.Except

/-! Bounded signed INT64 DELTA_BINARY_PACKED emission with fixed 128/4 geometry. -/

@[expose] public section

namespace Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer

inductive Error where
  | valueLimit
  | geometryLimit
  | blockLimit
  | byteLimit
  /-- Zero-based destination ordinal of an overflowing signed difference. -/
  | deltaOverflow (ordinal : Nat)
  | invariant
  deriving DecidableEq, Repr

namespace Internal

def blockSize : Nat := 128
def miniblockCount : Nat := 4
def miniblockSize : Nat := blockSize / miniblockCount

structure MiniPlan where
  width : Nat
  residuals : List Nat

structure BlockPlan where
  minimumCode : Nat
  count : Nat
  minis : List MiniPlan

def planMini (residuals : List Nat) : MiniPlan :=
  let maximum := residuals.foldl max 0
  ⟨if maximum = 0 then 0 else maximum.log2 + 1, residuals⟩

def planBlock (deltas : List Int) : BlockPlan :=
  let minimum := deltas.foldl min (deltas.headD 0)
  let residuals := deltas.map (fun delta => (delta - minimum).toNat)
  let minis := (List.range ((deltas.length + miniblockSize - 1) / miniblockSize)).map fun i =>
    planMini ((residuals.drop (i * miniblockSize)).take miniblockSize)
  ⟨ThriftCompact.zigzag minimum, deltas.length, minis⟩

def BlockPlan.size (plan : BlockPlan) : Nat :=
  (Hybrid.uleb plan.minimumCode).length + miniblockCount +
    (plan.minis.map fun mini => (miniblockSize / 8) * mini.width).sum

/-- One bounded block of differences, calculated as mathematical Ints. -/
def differences : Int64 → Nat → List Int64 → List Int → Except Error (List Int)
  | _, _, [], reversed => .ok reversed.reverse
  | previous, ordinal, value :: rest, reversed =>
    let delta := value.toInt - previous.toInt
    if delta < -(2 ^ 63 : Int) || delta ≥ (2 ^ 63 : Int) then .error (.deltaOverflow ordinal)
    else differences value (ordinal + 1) rest (delta :: reversed)

structure Cursor where
  previous : Int64
  ordinal : Nat
  bytes : Nat

/-- Plan a block at a time and charge its exact byte count before packing. -/
def planBlocks : Nat → Cursor → List Int64 → List BlockPlan → Except Error (List BlockPlan × Nat)
  | _, cursor, [], reversed => .ok (reversed.reverse, cursor.bytes)
  | 0, _, _ :: _, _ => .error .blockLimit
  | fuel + 1, cursor, values@(_ :: _), reversed => do
    let block := values.take blockSize
    let deltas ← differences cursor.previous cursor.ordinal block []
    let plan := planBlock deltas
    if cursor.bytes < plan.size then throw .byteLimit
    let next := ⟨block.getLastD cursor.previous, cursor.ordinal + block.length, cursor.bytes - plan.size⟩
    planBlocks fuel next (values.drop blockSize) (plan :: reversed)

def emitMini (plan : MiniPlan) : Miniblock :=
  let word := plan.residuals.foldr (fun digit high => digit ||| (high <<< plan.width)) 0
  ⟨UInt8.ofNat plan.width, KBytes.unpack ((miniblockSize / 8) * plan.width) word⟩

def emitBlock (plan : BlockPlan) : Block :=
  ⟨plan.minimumCode, plan.count, plan.minis.map emitMini,
    List.replicate (miniblockCount - plan.minis.length) 0⟩

structure Measured where
  header : Header
  blocks : List BlockPlan
  bytes : Nat

def Measured.wire (measured : Measured) : Bytes :=
  Bytes.ofList (Stream.wire ⟨measured.header, measured.blocks.map emitBlock⟩)

def plan (limits : Limits) (values : List Int64) : Except Error Measured := do
  let cap := min limits.values (Hybrid.runLimit - 1)
  let count := (values.take (cap + 1)).length
  if cap < count then throw .valueLimit
  if limits.blockValues < blockSize || limits.miniblocksPerBlock < miniblockCount then throw .geometryLimit
  let needed := (count - 1 + blockSize - 1) / blockSize
  if limits.blocks < needed then throw .blockLimit
  let first := values.headD 0
  let header : Header := ⟨blockSize, miniblockCount, count, ThriftCompact.zigzag first.toInt⟩
  let size := header.wire.length
  if limits.bytes < size then throw .byteLimit
  let (plans, remaining) ← planBlocks needed ⟨first, 1, limits.bytes - size⟩ values.tail []
  return ⟨header, plans, limits.bytes - remaining⟩

def Checked (limits : Limits) (values : List Int64) (measured : Measured) (wire : Bytes) : Prop :=
  wire.length = measured.bytes ∧ decode .int64 limits values.length wire = .ok values

instance (limits : Limits) (values : List Int64) (measured : Measured) (wire : Bytes) :
    Decidable (Checked limits values measured wire) := by
  unfold Checked
  infer_instance

end Internal

/-- Materialize only the admitted plan and certify exact length and readback
against the same immutable input and caller limits. -/
def encode (limits : Limits) (values : List Int64) : Except Error Bytes := do
  let measured ← Internal.plan limits values
  let wire := measured.wire
  if Internal.Checked limits values measured wire then return wire else throw .invariant

end Silmaril.Formats.Parquet.DeltaBinaryPacked.Writer
