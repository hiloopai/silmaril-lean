module

public import Silmaril.Machine.Stream.Page.Defs
public import Silmaril.Prelude.Stream.Fixed.Thms
import Silmaril.Prelude.Stream.Thms
import Silmaril.Proofs.Machine.Stream.Page

/-! # Observations of extensional machine pages -/

@[expose] public section

namespace Silmaril.Streams.PageContent

open Silmaril.Machine.Page (Page)

variable {h : Nat}

@[simp] theorem read_ofPage (p : Page h) (i : Fin (2 ^ h)) :
    (ofPage p).read i = p.readFin i := rfl

@[simp] theorem packedEquiv_ofPage (p : Page h) :
    packedEquiv h (ofPage p) = p.toPacked := rfl

@[simp] theorem packedEquiv_symm_apply (x : PackedLog h) :
    (packedEquiv h).symm x = ofPage (Page.ofPacked h x) := rfl

theorem ofPage_eq_iff (p q : Page h) :
    ofPage p = ofPage q ↔ ∀ i, i < 2 ^ h → p.read i = q.read i :=
  ⟨fun e => (Page.toPacked_eq_toPacked_iff p q).1 (congrArg (packedEquiv h) e),
    fun e => Quotient.sound (s := pageSetoid h) e⟩

theorem getByte_packedEquiv (p : PageContent h) (i : Fin (2 ^ h)) :
    (packedEquiv h p).getByte i = p.read i :=
  Proofs.Machine.Stream.Page.getByte_packedEquiv p i

theorem get_toByteStream (p : PageContent h) (i : Fin (2 ^ h)) :
    p.toByteStream.get i = p.read i := dite_eq_left i.isLt

theorem get_toByteStream_of_ge (p : PageContent h) {i : Nat} (hi : 2 ^ h ≤ i) :
    p.toByteStream.get i = 0 := dite_eq_right (Nat.not_lt_of_ge hi)

theorem get_toFixedBits (p : PageContent h) (i : Fin (2 ^ h)) (j : Nat) (hj : j < 8) :
    p.toFixedBits.val.bits.get (8 * i + j) = (p.read i).toNat.testBit (7 - j) := by
  change p.toByteStream.toBits.get (8 * i + j) = _
  rw [ByteStream.get_toBits_byte _ _ _ hj, get_toByteStream]

/-- The page's byte list is the packed value's list of little-endian lanes. -/
theorem toBytes_toFixedBits (p : PageContent h) :
    p.toFixedBits.toByteAligned.toBytes = (packedEquiv h p).toListLE :=
  Proofs.Machine.Stream.Page.toBytes_toFixedBits p

/-- The byte list of a concrete page enumerates its reads in address order. -/
theorem toBytes_ofPage (p : Page h) :
    (ofPage p).toFixedBits.toByteAligned.toBytes = (List.range (2 ^ h)).map p.read :=
  (toBytes_toFixedBits (ofPage p)).trans (Page.toListLE_toPacked p)

theorem read_ofFixedBits (s : FixedBits (8 * 2 ^ h)) (i : Fin (2 ^ h)) :
    (ofFixedBits s).read i = s.val.bits.toBytes.get i :=
  (Page.read_ofPacked h s.toPackedLE i.isLt).trans (FixedBits.getByte_toPackedLE s i.isLt)

theorem toPackedLE_toFixedBits (p : PageContent h) :
    p.toFixedBits.toPackedLE = packedEquiv h p :=
  Proofs.Machine.Stream.Page.toPackedLE_toFixedBits p

/-- Page observations and exact-length bit streams contain the same bytes. -/
def fixedBitsEquiv (h : Nat) : PageContent h ≃ FixedBits (8 * 2 ^ h) :=
  ⟨toFixedBits, ofFixedBits, by exact Proofs.Machine.Stream.Page.ofFixedBits_toFixedBits,
    by exact Proofs.Machine.Stream.Page.toFixedBits_ofFixedBits⟩

theorem toFixedBits_compose (l r : Page h) :
    (ofPage (Page.compose l r)).toFixedBits.val =
      (ofPage l).toFixedBits.val.cat (ofPage r).toFixedBits.val :=
  Proofs.Machine.Stream.Page.toFixedBits_compose l r

theorem toFixedBits_left (p : Page (h + 1)) :
    (ofPage p.left).toFixedBits.val = (ofPage p).toFixedBits.val.take (8 * 2 ^ h) :=
  Proofs.Machine.Stream.Page.toFixedBits_left p

theorem toFixedBits_right (p : Page (h + 1)) :
    (ofPage p.right).toFixedBits.val = (ofPage p).toFixedBits.val.drop (8 * 2 ^ h) :=
  Proofs.Machine.Stream.Page.toFixedBits_right p

/-- The specialization to pages with exactly `2 ^ (2 ^ depth)` bytes. -/
def depthEquiv (depth : Nat) : PageContent (2 ^ depth) ≃ FixedBits (8 * 2 ^ (2 ^ depth)) :=
  fixedBitsEquiv (2 ^ depth)

/-- The 4 KiB page uses height 12 and has exactly 32768 bits. -/
abbrev page4KEquiv : PageContent 12 ≃ FixedBits 32768 := fixedBitsEquiv 12

end Silmaril.Streams.PageContent
