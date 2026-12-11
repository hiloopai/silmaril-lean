module

public import Silmaril.Crypto.SHA1.Defs
public import Silmaril.Crypto.SHA256
public import Silmaril.X86.Datatype.Packed.Defs

/-! Pure SHA register functions. Index zero is the least significant word.
FIPS message words are already parsed as big-endian integers. -/

@[expose] public section

namespace Silmaril.X86.Intrinsics.SHA

open Silmaril.Crypto

abbrev Xmm := Fin 4 → UInt32
abbrev Ymm := Fin 4 → UInt64
abbrev QPair := Fin 2 → UInt64

theorem dwords : Datatype.Packed 128 32 := ⟨by decide, by decide⟩
theorem qwords : Datatype.Packed 256 64 := ⟨by decide, by decide⟩
theorem shortQwords : Datatype.Packed 128 64 := ⟨by decide, by decide⟩

def read32 (x : BitVec 128) : Xmm := fun i => UInt32.ofBitVec (dwords.get x i)
def write32 (x : Xmm) : BitVec 128 := dwords.pack fun i => (x i).toBitVec
def read64 (x : BitVec 256) : Ymm := fun i => UInt64.ofBitVec (qwords.get x i)
def write64 (x : Ymm) : BitVec 256 := qwords.pack fun i => (x i).toBitVec
def readPair (x : BitVec 128) : QPair := fun i => UInt64.ofBitVec (shortQwords.get x i)

def lanes {α : Type} (lo x y hi : α) (i : Fin 4) : α :=
  match i.val with
  | 0 => lo
  | 1 => x
  | 2 => y
  | _ => hi

/-! SHA-1 schedules run from the high lane to the low lane. -/

def sha1msg1 (x y : Xmm) : Xmm :=
  lanes (y 2 ^^^ x 0) (y 3 ^^^ x 1) (x 0 ^^^ x 2) (x 1 ^^^ x 3)

def sha1msg2 (x y : Xmm) : Xmm :=
  let w16 := rotl32 (y 2 ^^^ x 3) 1
  lanes (rotl32 (w16 ^^^ x 0) 1) (rotl32 (y 0 ^^^ x 1) 1)
    (rotl32 (y 1 ^^^ x 2) 1) w16

def sha1nexte (x y : Xmm) : Xmm :=
  lanes (y 0) (y 1) (y 2) (y 3 + rotl32 (x 3) 30)

def abcd (s : SHA1.State) : Xmm :=
  let (a,b,c,d,_) := s
  lanes d c b a

def withE (w : Xmm) (e : UInt32) : Xmm := lanes (w 0) (w 1) (w 2) (w 3 + e)

def fourRounds (t : Nat) (s : SHA1.State) (w : Xmm) : SHA1.State :=
  let s := SHA1.round s (t, w 3)
  let s := SHA1.round s (t+1, w 2)
  let s := SHA1.round s (t+2, w 1)
  SHA1.round s (t+3, w 0)

/-- The first supplied word already includes E. The low two immediate bits
select one 20-round group, constant across the four steps. -/
def sha1rnds4 (x we : Xmm) (imm : UInt8) : Xmm :=
  abcd (fourRounds (20 * (imm.toNat % 4)) (x 3, x 2, x 1, x 0, 0) we)

/-! SHA-2 schedules run from low to high. Both widths use the same wiring. -/

def msg1 {α : Type} [Add α] (s0 : α → α) (x : Fin 4 → α) (next : α) : Fin 4 → α :=
  lanes (s0 (x 1) + x 0) (s0 (x 2) + x 1) (s0 (x 3) + x 2) (s0 next + x 3)

def msg2 {α : Type} [Add α] (s1 : α → α) (x y : Fin 4 → α) : Fin 4 → α :=
  let lo := s1 (y 2) + x 0
  let hi := s1 (y 3) + x 1
  lanes lo hi (s1 lo + x 2) (s1 hi + x 3)

abbrev Working (α : Type) := α × α × α × α × α × α × α × α

def abef {α : Type} (s : Working α) : Fin 4 → α :=
  let (a,b,_,_,e,f,_,_) := s
  lanes f e b a

def cdgh {α : Type} (s : Working α) : Fin 4 → α :=
  let (_,_,c,d,_,_,g,h) := s
  lanes h g d c

def joinState {α : Type} (dst src : Fin 4 → α) : Working α :=
  (src 3, src 2, dst 3, dst 2, src 1, src 0, dst 1, dst 0)

def sha256msg1 (x y : Xmm) : Xmm := msg1 SHA256.sigma0 x (y 0)
def sha256msg2 (x y : Xmm) : Xmm := msg2 SHA256.sigma1 x y

/-- The third argument represents the implicit XMM0. -/
def sha256rnds2 (dst src wk : Xmm) : Xmm :=
  let s := SHA256.roundStep (joinState dst src) (wk 0, 0)
  abef (SHA256.roundStep s (wk 1, 0))

/-! FIPS 180-4 §§4.1.3 and 6.4.2, scalar SHA-512 steps on wrapping words. -/

def ror (x : UInt64) (n : Nat) : UInt64 := UInt64.ofBitVec (x.toBitVec.rotateRight n)
def small0 (x : UInt64) := ror x 1 ^^^ ror x 8 ^^^ (x >>> 7)
def small1 (x : UInt64) := ror x 19 ^^^ ror x 61 ^^^ (x >>> 6)
def big0 (x : UInt64) := ror x 28 ^^^ ror x 34 ^^^ ror x 39
def big1 (x : UInt64) := ror x 14 ^^^ ror x 18 ^^^ ror x 41

def round512 (s : Working UInt64) (k w : UInt64) : Working UInt64 :=
  let (a,b,c,d,e,f,g,h) := s
  let ch := (e &&& f) ^^^ ((~~~e) &&& g)
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t := h + big1 e + ch + k + w
  (t + (big0 a + maj), a, b, c, d + t, e, f, g)

def next512 (rev : List UInt64) : UInt64 :=
  small1 (rev.getD 1 0) + rev.getD 6 0 + small0 (rev.getD 14 0) + rev.getD 15 0

def vsha512msg1 (x : Ymm) (y : QPair) : Ymm := msg1 small0 x (y 0)
def vsha512msg2 (x y : Ymm) : Ymm := msg2 small1 x y
def vsha512rnds2 (dst src : Ymm) (wk : QPair) : Ymm :=
  let s := round512 (joinState dst src) (wk 0) 0
  abef (round512 s (wk 1) 0)

/-! Four-word schedules. The caller supplies the intervening XOR or
aligned addition between the two message instructions. -/

def lowFirst {α : Type} (x : Fin 4 → α) := [x 0, x 1, x 2, x 3]
def highFirst {α : Type} (x : Fin 4 → α) := [x 3, x 2, x 1, x 0]

def schedule1 (a b c d : Xmm) : Xmm :=
  sha1msg2 (fun i => c i ^^^ sha1msg1 a b i) d

def alignAdd {α : Type} [Add α] (x c d : Fin 4 → α) : Fin 4 → α :=
  fun i => lanes (c 1) (c 2) (c 3) (d 0) i + x i

def schedule256 (a b c d : Xmm) : Xmm :=
  sha256msg2 (alignAdd (sha256msg1 a b) c d) d

def schedule512 (a b c d : Ymm) : Ymm :=
  vsha512msg2 (alignAdd (vsha512msg1 a (fun i => b (i.castAdd 2))) c d) d

/-- Extend a reversed SHA-512 schedule by four FIPS steps. -/
def extend512 (rev : List UInt64) : List UInt64 :=
  let push := fun xs => next512 xs :: xs
  push (push (push (push rev)))

end Silmaril.X86.Intrinsics.SHA
