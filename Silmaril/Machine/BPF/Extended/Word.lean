module

public import Silmaril.Machine.BPF.ISA.Defs

/-! RFC 9669 §§4–5. Arithmetic takes place at the instruction width.
The conversion back to a register zero-extends, even for signed ALU32. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Extended
open ISA ISA.Extended

abbrev Word := BitVec 64

def bits : Width → Nat
  | .w32 => 32
  | .w64 => 64

def bytes : Size → Nat
  | .b => 1
  | .h => 2
  | .w => 4
  | .dw => 8

def small : SmallSize → Size
  | .b => .b
  | .h => .h
  | .w => .w

/-- `srem` uses truncation toward zero. BitVec division by zero gives zero,
and remainder by zero gives the dividend. -/
def aluBits {n : Nat} (op : Alu) (x y : BitVec n) : BitVec n :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x.udiv y
  | .sdiv => x.sdiv y
  | .mod => x.umod y
  | .smod => x.srem y
  | .or => x ||| y
  | .and => x &&& y
  | .xor => x ^^^ y
  | .lsh => x <<< (y.toNat % n)
  | .rsh => x >>> (y.toNat % n)
  | .arsh => x.sshiftRight (y.toNat % n)
  | .mov => y

def alu (w : Width) (op : Alu) (x y : Word) : Word :=
  (aluBits op (x.setWidth (bits w)) (y.setWidth (bits w))).setWidth 64

def movsx (w : Width) (size : SmallSize) (x : Word) : Word :=
  ((x.setWidth (8 * bytes (small size))).signExtend (bits w)).setWidth 64

def compare (w : Width) (op : Cond) (x y : Word) : Bool :=
  let a := x.setWidth (bits w)
  let b := y.setWidth (bits w)
  match op with
  | .eq => a == b
  | .ne => a != b
  | .set => (a &&& b) != 0
  | .gt => b.ult a
  | .ge => b.ule a
  | .lt => a.ult b
  | .le => a.ule b
  | .sgt => b.slt a
  | .sge => b.sle a
  | .slt => a.slt b
  | .sle => a.sle b

def byteAt (x : Word) (i : Nat) : Byte :=
  (x >>> (8 * i)).setWidth 8

/-- Positions in address order, for loads and stores. -/
def lane (order : Endian) (count index : Nat) : Nat :=
  match order with
  | .little => index
  | .big => count - 1 - index

def swap (host : Endian) (op : Swap) (width : SwapWidth) (x : Word) : Word :=
  let count := match width with | .w16 => 2 | .w32 => 4 | .w64 => 8
  let reverse : Bool := match op with
    | .bswap => true
    | .le => host == .big
    | .be => host == .little
  if reverse then
    (List.range count).foldl (fun acc i => (acc <<< 8) ||| (byteAt x i).setWidth 64) 0
  else
    (x.setWidth (8 * count)).setWidth 64

/-- RMW operands come from the pre-state. The optional register receives
the zero-extended old value. CMPXCHG returns it in R0 on both paths. -/
def atomicUpdate (w : Width) (op : Atomic) (src : Reg) (old value expected : Word) :
    Word × Option Reg :=
  let simple := fun (op : Alu) (fetch : Bool) =>
    (alu w op old value, if fetch then some src else none)
  match op with
  | .add f => simple .add f
  | .or f => simple .or f
  | .and f => simple .and f
  | .xor f => simple .xor f
  | .xchg => (value, some src)
  | .cmpxchg => (if compare w .eq old expected then value else old, some 0)

end Silmaril.Machine.BPF.Extended
