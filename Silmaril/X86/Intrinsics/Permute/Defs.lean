module

public import Silmaril.X86.Intrinsics.Words.Defs

/-! Bit-preserving selection. Element indices start at the low end of each image. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Words

open Datatype

variable {bits : Nat} {s : WordSize} (p : Words bits s)

/-- Total source selector. Reads past the high end return zero. -/
def pick (x : BitVec bits) (i : Nat) : BitVec s.bits :=
  if h : i < bits / s.bits then p.lanes.get x ⟨i, h⟩ else 0

/-- Immediate with four two-bit selectors. -/
def select4 (imm : BitVec 8) (i : Nat) : Nat :=
  (imm.extractLsb' (2 * (i % 4)) 2).toNat

inductive Shuffle where
  | bytes | dwords | highWords | lowWords | shufPS | shufPD
  | permilPS | permilPD | permilPDImm | permQImm
  | unpackLo | unpackHi | alignBytes | leftBytes | rightBytes
  | dupLow | dupHigh | broadcast | broadcastPair
  | blend | blendVariable | perm | permTwo | align | blocks | perm2x128
  deriving DecidableEq, Repr

/-- x and y are the data tables in that order. ctrl contains variable selectors. -/
def shuffled (op : Shuffle) (x y ctrl : BitVec bits) (imm : BitVec 8)
    (i : p.Index) : BitVec s.bits :=
  let j := i.val
  let count := bits / s.bits
  let per := 128 / s.bits
  let block := j / per
  let base := block * per
  let pos := j % per
  let c := p.lanes.get ctrl i
  let sel := select4 imm j
  match op with
  | .bytes => if c.msb then 0 else p.pick x (base + c.toNat % 16)
  | .dwords => p.pick x (base + sel)
  | .highWords => p.pick x (if pos < 4 then j else base + 4 + sel)
  | .lowWords => p.pick x (if pos < 4 then base + sel else j)
  | .shufPS => p.pick (if pos < 2 then x else y) (base + sel)
  | .shufPD => p.pick (if pos == 0 then x else y) (base + (imm.getLsbD j).toNat)
  | .permilPS => p.pick x (base + c.toNat % 4)
  | .permilPD => p.pick x (base + (c.getLsbD 1).toNat)
  | .permilPDImm => p.pick x (base + (imm.getLsbD j).toNat)
  | .permQImm => p.pick x (j / 4 * 4 + sel)
  | .unpackLo | .unpackHi =>
    let start := if op == .unpackHi then per / 2 else 0
    p.pick (if pos % 2 == 0 then x else y) (base + start + pos / 2)
  | .alignBytes =>
    let k := pos + imm.toNat
    if k ≥ 32 then 0 else p.pick (if k < 16 then y else x) (base + k % 16)
  | .leftBytes => if pos < imm.toNat then 0 else p.pick x (j - imm.toNat)
  | .rightBytes => if pos + imm.toNat ≥ 16 then 0 else p.pick x (j + imm.toNat)
  | .dupLow => p.pick x (j / 2 * 2)
  | .dupHigh => p.pick x (j / 2 * 2 + 1)
  | .broadcast => p.pick x 0
  | .broadcastPair => p.pick x (j % 2)
  | .blend => p.lanes.get (if imm.getLsbD (j % 8) then y else x) i
  | .blendVariable => p.lanes.get (if c.msb then y else x) i
  | .perm => p.pick x (c.toNat % count)
  | .permTwo =>
    let k := c.toNat % (2 * count)
    p.pick (if k < count then x else y) (k % count)
  | .align =>
    let k := j + imm.toNat % count
    p.pick (if k < count then y else x) (k % count)
  | .blocks =>
    let k := if bits == 256 then (imm.getLsbD block).toNat else select4 imm block
    p.pick (if j < count / 2 then x else y) (k * per + pos)
  | .perm2x128 =>
    let k := select4 imm (2 * block)
    if imm.getLsbD (4 * block + 3) then 0
    else p.pick (if k < 2 then x else y) (k % 2 * per + pos)

def shuffle (op : Shuffle) (x y ctrl : BitVec bits) (imm : BitVec 8 := 0)
    (m : Mask := .all) (old : BitVec bits := x) :=
  p.write m old (p.shuffled op x y ctrl imm)

/-- Blend using k instead of the MSBs. Clear bits select x or zero, never a third image. -/
def blendK (x y : BitVec bits) (m : Mask) : BitVec bits := p.write m x (p.lanes.get y)

def selected (m : Mask) : List p.Index :=
  (List.finRange _).filter fun i => m.active i.val

/-- Compress writes consecutively and applies merge/zero to the remaining tail. -/
def compress (x old : BitVec bits) (m : Mask) : BitVec bits :=
  let indices := p.selected m
  p.lanes.pack fun i =>
    match indices[i.val]? with
    | some j => p.lanes.get x j
    | none => m.fallback (p.lanes.get old i)

/-- Expand consumes one low source element for each set bit. -/
def expand (x old : BitVec bits) (m : Mask) : BitVec bits :=
  let indices := p.selected m
  p.write m old fun i => p.pick x (indices.idxOf i)

end Silmaril.X86.Intrinsics.Words
