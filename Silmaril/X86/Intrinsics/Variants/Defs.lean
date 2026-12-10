module

public import Silmaril.X86.Intrinsics.Products.Defs
public import Silmaril.X86.Intrinsics.Convert.Defs
public import Silmaril.X86.Intrinsics.Horizontal.Defs

/-! Alternate register widths and signedness in the Intel SSE/AVX inventory. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics

open Datatype Numeric Numeric.Ieee754

/-- AVX_VNNI_INT8/INT16 both-unsigned variants. Accumulate and saturate
unsigned when both sources are unsigned. Mixed variants use Words.dot. -/
def Words.unsignedDot {bits s} (p : Words bits s) (q : Words bits .dword)
    (sat : Bool) (acc x y : BitVec bits) : BitVec bits :=
  let count := 32 / s.bits
  q.lanes.pack fun i =>
    let n := (q.read .unsigned acc i).toInt +
      p.products .unsigned .unsigned x y (i.val * count) count
    if sat then Words.clamp .dword .unsigned n else BitVec.ofInt _ n

namespace MM

/-- Only the 64-bit register alternatives of the listed SSE families. -/
theorem words (s : WordSize) : Words 64 s :=
  ⟨by cases s <;> exact ⟨by decide, by decide⟩⟩

def toPI {F} (p : FP 128 F) (trunc : Bool) (rc : RoundingMode) (x : BitVec 128) :=
  Convert.toInt p (words .dword) .signed trunc (.supplied rc) x

def piToDouble (rc : RoundingMode) (x : BitVec 64) :=
  Convert.fromInt (words .dword) (FP.pd .xmm) .signed (.supplied rc) x

/-- Legacy CVTPI2PS preserves the old high qword. -/
def piToSingle (rc : RoundingMode) (old : BitVec 128) (x : BitVec 64) : Output 128 4 :=
  let r := Convert.fromInt (words .dword) (FP.ps .xmm) .signed (.supplied rc) x
  ⟨old.extractLsb' 64 64 ++ r.value.setWidth 64, r.flags⟩

def mulLowDwords (x y : BitVec 64) : BitVec 64 :=
  .ofNat 64 ((x.setWidth 32).toNat * (y.setWidth 32).toNat)

def shuffleBytes (x ctrl : BitVec 64) : BitVec 64 :=
  let b := words .byte
  b.lanes.pack fun i =>
    let c := b.lanes.get ctrl i
    if c.msb then 0 else b.pick x (c.toNat % 8)

def align (imm : BitVec 8) (x y : BitVec 64) : BitVec 64 :=
  ((x ++ y) >>> (8 * imm.toNat)).setWidth 64

def horizontal (s : WordSize) (op : Words.Op) (x y : BitVec 64) : BitVec 64 :=
  let p := words s
  p.lanes.pack fun i =>
    let pair := pairSource (64 / s.bits) i.val
    let a := if pair.1 then x else y
    op.eval s (p.pick a pair.2) (p.pick a (pair.2 + 1))

end MM
end Silmaril.X86.Intrinsics
