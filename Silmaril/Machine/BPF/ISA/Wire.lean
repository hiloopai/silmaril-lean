module

public import Silmaril.Machine.BPF.ISA.Types

/-! Raw slot codec. Endianness orders the halves of each integer recursively.
In the register byte the first half in ABI order is the destination. -/

@[expose] public section
namespace Silmaril.Machine.BPF.ISA

abbrev Bytes2 := Byte × Byte
abbrev Bytes4 := Bytes2 × Bytes2
abbrev Slot := Bytes2 × Bytes2 × Bytes4

namespace Wire

def split (e : Endian) (n : Nat) (x : BitVec (n + n)) : BitVec n × BitVec n :=
  match e with
  | .little => (x.extractLsb' 0 n, x.extractLsb' n n)
  | .big => (x.extractLsb' n n, x.extractLsb' 0 n)

def join {n : Nat} (e : Endian) (p : BitVec n × BitVec n) : BitVec (n + n) :=
  match e with
  | .little => p.2 ++ p.1
  | .big => p.1 ++ p.2

def put32 (e : Endian) (x : Imm) : Bytes4 :=
  let halves := split e 16 x
  (split e 8 halves.1, split e 8 halves.2)

def get32 (e : Endian) (p : Bytes4) : Imm :=
  join e (join e p.1, join e p.2)

def bytes (s : Slot) : List Byte :=
  let ((a, b), (c, d), (f, g), (h, i)) := s
  [a, b, c, d, f, g, h, i]

/-- Reject a partial final slot. The empty sequence is representable. -/
def read : List Byte → Option (List Slot)
  | [] => some []
  | a :: b :: c :: d :: f :: g :: h :: i :: rest =>
    (read rest).map (((a, b), (c, d), (f, g), (h, i)) :: ·)
  | _ => none

def write (slots : List Slot) : List Byte := slots.flatMap bytes

end Wire

def Classic.Raw.pack (e : Endian) (r : Classic.Raw) : Slot :=
  (Wire.split e 8 r.code, (r.jt, r.jf), Wire.put32 e r.k)

def Classic.Raw.unpack (e : Endian) (s : Slot) : Classic.Raw :=
  ⟨Wire.join e s.1, s.2.1.1, s.2.1.2, Wire.get32 e s.2.2⟩

def Extended.Raw.pack (e : Endian) (r : Extended.Raw) : Slot :=
  ((r.code, Wire.join e (r.dst, r.src)), Wire.split e 8 r.off, Wire.put32 e r.imm)

def Extended.Raw.unpack (e : Endian) (s : Slot) : Extended.Raw :=
  let regs := Wire.split e 4 s.1.2
  ⟨s.1.1, regs.1, regs.2, Wire.join e s.2.1, Wire.get32 e s.2.2⟩

end Silmaril.Machine.BPF.ISA
