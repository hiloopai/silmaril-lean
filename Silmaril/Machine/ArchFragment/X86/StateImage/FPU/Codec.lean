module

public import Silmaril.Machine.ArchFragment.X86.StateImage.FPU.Defs
public import Silmaril.Machine.ArchFragment.X86.StateImage.Codec

/-! # Reading saved x87 and SSE bits independently of instruction execution -/

@[expose] public section

namespace Silmaril.Machine.ArchFragment.X86.StateImage.FPU
open Silmaril.Numeric.Ieee754 (X87Extended80)

def savedSlot (o : Operand) (x : Image (fsave o)) (i : Fin 8) : X87Extended80 :=
  .ofBits (x.bits.extractLsb' (8 * ((env o).size + 10 * i.val)) 80)

/-- Project the stored full tag, even if inconsistent with the data. -/
def savedState (o : Operand) (x : Image (fsave o)) : X87State.State :=
  let sw := x.bits.extractLsb' (8 * o.stride) 16
  { read := fun r => savedSlot o x (logical sw r)
    status := sw
    control := x.bits.extractLsb' 0 16
    tag := x.bits.extractLsb' (16 * o.stride) 16 }

def fxST {p : Pointers} (x : Image (fx p)) (i : Fin 8) : X87Extended80 :=
  .ofBits (x.bits.extractLsb' (8 * (32 + 16 * i.val)) 80)

def xmm {p : Pointers} (x : Image (fx p)) (i : Fin 16) : BitVec 128 :=
  x.bits.extractLsb' (8 * (160 + 16 * i.val)) 128

/-- The allowed mask comes from the caller's profile, never the untrusted image. -/
def mxcsr? {p : Pointers} (x : Image (fx p)) (allowed : BitVec 32) : Option (BitVec 32) :=
  let w := x.bits.extractLsb' (8 * 24) 32
  if w &&& ~~~allowed == 0 then some w else none

def occupied (tag : BitVec 16) (r : Fin 8) : Bool :=
  tag.extractLsb' (2 * r.val) 2 != 3

/-- Linux twd_fxsr_to_i387 convention for an occupied slot. -/
def classify (v : X87Extended80) : Nat :=
  if v.exponent == 0 then (if v.significand == 0 then 1 else 2)
  else if v.exponent == 0x7fff || !v.integerBit then 2 else 0

/-- Reconstruct a candidate full tag. The low FTW byte indexes physical slots. -/
def fxState {p : Pointers} (x : Image (fx p)) : X87State.State :=
  let sw := x.bits.extractLsb' 16 16
  let bank := fun r => fxST x (logical sw r)
  let tag := (List.finRange 8).foldl (fun acc r =>
    let t := if x.bits.getLsbD (32 + r.val) then classify (bank r) else 3
    acc + (t <<< (2 * r.val))) 0
  { read := bank, status := sw, control := x.bits.extractLsb' 0 16, tag := .ofNat 16 tag }

end Silmaril.Machine.ArchFragment.X86.StateImage.FPU
