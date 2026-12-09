module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Machine.Page.Packed.Thms
public import Silmaril.Prelude.Stream.Fixed.Defs
import Init.Data.BitVec.Lemmas
import Init.Omega

/-! # Extensional machine pages

The quotient identifies pages that give the same in-bounds byte reads. Its packed
representation has `2 ^ h` byte lanes, in read order starting at the low lane.
-/

@[expose] public section

namespace Silmaril.Streams

open Silmaril.Machine.Page (Page)

/-- Equality of the `2 ^ h` in-bounds byte observations. -/
def pageSetoid (h : Nat) : Setoid (Page h) where
  r p q := ∀ i, i < 2 ^ h → p.read i = q.read i
  iseqv := ⟨fun _ _ _ => rfl, fun h i hi => (h i hi).symm,
    fun a b i hi => (a i hi).trans (b i hi)⟩

/-- The bytes of a machine page, modulo its compressed tree shape. -/
abbrev PageContent (h : Nat) := Quotient (pageSetoid h)

namespace PageContent

variable {h : Nat}

/-- Take the observational class of a page. -/
def ofPage (p : Page h) : PageContent h := Quotient.mk _ p

/-- Observe an in-bounds byte of any representative. -/
def read (p : PageContent h) (i : Fin (2 ^ h)) : UInt8 :=
  Quotient.liftOn p (fun q => q.readFin i) (fun _ _ e => e i i.isLt)

/-- Packed byte lanes of the quotient, with byte zero in the least-significant lane. -/
def packedEquiv (h : Nat) : PageContent h ≃ PackedLog h where
  toFun p := Quotient.liftOn p Page.toPacked
    (fun a b e => (Page.toPacked_eq_toPacked_iff a b).2 e)
  invFun x := ofPage (Page.ofPacked h x)
  left_inv p := Quotient.inductionOn p fun a =>
    Quotient.sound (fun _ hi => Page.read_ofPacked_toPacked a hi)
  right_inv x := Page.toPacked_ofPacked h x

/-- The bytes of the page in address order, using zero at or after EOF. -/
def toByteStream (p : PageContent h) : ByteStream :=
  ⟨fun i => if hi : i < 2 ^ h then p.read ⟨i, hi⟩ else 0⟩

/-- Read the bytes in address order and expand each one MSB first. -/
def toFixedBits (p : PageContent h) : FixedBits (8 * 2 ^ h) :=
  ⟨{ bits := p.toByteStream.toBits
     bitLength := 8 * 2 ^ h
     zeroTail := by
       intro i hi
       have heof : ¬i / 8 < 2 ^ h := by omega
       simp [ByteStream.toBits, ByteStream.toBitVecs, BitVecStream.toBits, toByteStream, heof] },
    rfl⟩

/-- Interpret a stream as page bytes in address order, compressing the resulting tree. -/
def ofFixedBits (s : FixedBits (8 * 2 ^ h)) : PageContent h :=
  ofPage (Page.ofPacked h s.toPackedLE)

end PageContent
end Silmaril.Streams
