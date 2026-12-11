module

public import Silmaril.X86.Intrinsics.Permute.Defs

/-! SSE4.2 packed string comparisons. Intel SDM Vol. 2B §4.1. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.Strings

open Datatype Numeric

structure Comparison where
  index : Nat
  mask : BitVec 128
  cf : Bool
  zf : Bool
  sf : Bool
  oflag : Bool
  deriving DecidableEq, Repr

variable {s : WordSize} (p : Words 128 s)

def length (x : BitVec 128) (explicitLen : Option Int) : Nat :=
  let n := 128 / s.bits
  match explicitLen with
  | some k => min n k.natAbs
  | none => ((List.range n).find? fun i => p.pick x i == 0).getD n

/-- IntRes1. Invalid slots are handled per Table 4-7. Ordered search
checks only the portion of the first operand that fits starting at j. -/
def aggregate (imm : BitVec 8) (x y : BitVec 128) (nx ny j : Nat) : Bool :=
  let sg := if imm.getLsbD 1 then Signedness.signed else .unsigned
  let a := fun i => Words.number s sg (p.pick x i)
  let b := fun i => Words.number s sg (p.pick y i)
  match imm.toNat / 4 % 4 with
  | 0 => decide (j < ny) && (List.range nx).any fun i => a i == b j
  | 1 => decide (j < ny) && (List.range (nx / 2)).any fun i =>
      decide (a (2*i) ≤ b j ∧ b j ≤ a (2*i+1))
  | 2 => if j < nx then decide (j < ny) && a j == b j else decide (ny ≤ j)
  | _ => (List.range (min nx (128 / s.bits - j))).all fun i =>
      decide (i + j < ny) && a i == b (i + j)

def polarity (imm : BitVec 8) (valid matched : Bool) : Bool :=
  if imm.getLsbD 4 && (!imm.getLsbD 5 || valid) then !matched else matched

def resultBits (imm : BitVec 8) (x y : BitVec 128) (nx ny : Nat) : BitVec (128 / s.bits) :=
  maskBits fun j => polarity imm (decide (j.val < ny)) (aggregate p imm x y nx ny j.val)

def report (imm : BitVec 8) (r : BitVec (128 / s.bits)) (nx ny : Nat) : Comparison :=
  let n := 128 / s.bits
  let high := imm.getLsbD 6
  let indices := if high then (List.range n).reverse else List.range n
  let idx := (indices.find? r.getLsbD).getD n
  let img := if high then p.fromMask (r.setWidth 64) else r.setWidth 128
  ⟨idx, img, r != 0, decide (ny < n), decide (nx < n), r.getLsbD 0⟩

/-- None specifies implicit NUL termination. Explicit lengths are signed
GPR values already interpreted at the selected operand width. -/
def compare (imm : BitVec 8) (x y : BitVec 128) (lengths : Option (Int × Int) := none) :
    Comparison :=
  let slots := Words.ofWidth .xmm (if imm.getLsbD 0 then .word else .byte)
  let nx := length slots x (lengths.map Prod.fst)
  let ny := length slots y (lengths.map Prod.snd)
  report slots imm (resultBits slots imm x y nx ny) nx ny

end Silmaril.X86.Intrinsics.Strings
