module

public import Silmaril.X86.Intrinsics.Permute.Defs

/-! Register transfers and immediate field selection. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Move

open Datatype Numeric.Ieee754

variable {bits small big : Nat} {s : WordSize} {F : Std.Interchange}

/-- MOVD/Q/W or KMOV. Truncate to the transfer width, then zero-extend. -/
def low {src dst : Nat} (width : Nat) (x : BitVec src) : BitVec dst :=
  (x.setWidth width).setWidth dst

def packed (p : Words bits s) (x old : BitVec bits) (m : Mask := .all) :=
  p.write m old (p.lanes.get x)

def scalar (p : FP 128 F) (upper x old : BitVec 128) (m : Mask := .all) :=
  (p.run .scalar upper old m false fun i => .pure (p.read x i)).value

/-- MOVHLPS copies the high half of y into the low half. MOVLHPS does the converse. -/
def half (highToLow : Bool) (x y : BitVec 128) : BitVec 128 :=
  if highToLow then x.extractLsb' 64 64 ++ y.extractLsb' 64 64
  else y.setWidth 64 ++ x.setWidth 64

def extract (p : Words 128 s) (imm : BitVec 8) (x : BitVec 128) : BitVec s.bits :=
  p.pick x (imm.toNat % (128 / s.bits))

def insert (p : Words 128 s) (imm : BitVec 8) (x : BitVec 128) (y : BitVec s.bits) :=
  p.lanes.pack fun i => if i.val = imm.toNat % (128 / s.bits) then y else p.lanes.get x i

/-- INSERTPS zeros the low-nibble-selected slots *after* replacing the target. -/
def insertPS (imm : BitVec 8) (x y : BitVec 128) :=
  let p := Words.ofWidth .xmm .dword
  let v := insert p (imm >>> 4) x (extract p (imm >>> 6) y)
  packed p v 0 (.zero ((~~~imm).setWidth 64))

/-- The mask applies to the entire result, including slots outside the inserted block. -/
def insertBlock (p : Words big s) (q : Words small s) (imm : BitVec 8)
    (x : BitVec big) (y : BitVec small) (old : BitVec big := x) (m : Mask := .all) :=
  let count := small / s.bits
  p.write m old fun i =>
    if i.val / count = imm.toNat % (big / small) then q.pick y (i.val % count)
    else p.lanes.get x i

def extractBlock (p : Words big s) (q : Words small s) (imm : BitVec 8)
    (x : BitVec big) (old : BitVec small := 0) (m : Mask := .all) :=
  let base := imm.toNat % (big / small) * (small / s.bits)
  q.write m old fun i => p.pick x (base + i.val)

/-- VPBROADCASTMB2Q/MW2D copy the entire low mask byte/word into each lane. -/
def broadcastK (p : Words bits s) (k : BitVec 64) :=
  p.lanes.pack fun _ => low (if s == .qword then 8 else 16) k

end Silmaril.X86.Intrinsics.Move

namespace Silmaril.X86.Intrinsics.Words

open Datatype

variable {bits : Nat} {s : WordSize} (p : Words bits s)

/-- Compare to all earlier source slots, even those whose output is inactive. -/
def conflict (x old : BitVec bits) (m : Mask := .all) :=
  p.write m old fun i => maskBits fun j : Fin s.bits =>
    decide (j.val < i.val) && p.pick x j.val == p.lanes.get x i

def matchesIn (x y : BitVec bits) :=
  maskBits fun i : p.Index =>
    (List.finRange _).any fun j => p.lanes.get x i == p.lanes.get y j

/-- VP2INTERSECT returns two k images, first indexed by x then by y. -/
def intersect (x y : BitVec bits) := (p.matchesIn x y, p.matchesIn y x)

/-- VPMULTISHIFTQB takes controls first. Windows wrap within a qword. -/
def multiShift (w : Width) (ctrl data old : BitVec w.bits) (m : Mask := .all) :=
  let b := ofWidth w .byte
  b.write m old fun i =>
    let q := (ofWidth w .qword).pick data (i.val / 8)
    (q.rotateRight (b.lanes.get ctrl i).toNat).setWidth 8

/-- VPSHUFBITQMB takes data first. Inactive k bits clear. -/
def shuffleBits (w : Width) (data ctrl : BitVec w.bits) (m : Mask := .all) :=
  let b := ofWidth w .byte
  maskBits fun i : b.Index =>
    let q := (ofWidth w .qword).pick data (i.val / 8)
    m.active i.val && q.getLsbD ((b.lanes.get ctrl i).toNat % 64)

end Silmaril.X86.Intrinsics.Words
