module

public import Silmaril.Formats.Sqlite.BTree.Wire.Blob.Thms
public import Silmaril.Formats.Sqlite.BTree.Wire.Roles.Thms

/-! The image of an overflow page includes the link, unused content and
reserved tail. Its contribution depends on the bytes still needed. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.BTree.Wire

/-- One local step. Following the link and proving distinct ownership are
separate obligations. -/
structure OverflowPage (i : File.Image) (n remaining : Nat) where
  page : File.View
  next : Nat
  chunk : List UInt8
  located : i.page? n = some page
  step : Roles.OverflowAt i n remaining next chunk

namespace OverflowPage
variable {i : File.Image} {n r : Nat}

instance : Blob.Image (OverflowPage i n r) := Blob.imageOfBytes (Blob.bytes ∘ page)
instance : Blob.Bytes (OverflowPage i n r) := Blob.Bytes.ofFn (Blob.bytes ∘ page)
instance : Blob.Sized (OverflowPage i n r) := Blob.Sized.ofBytes i.header.pageSize fun p =>
  p.page.materialize_length.trans (File.Image.page?_spec _ _ _ p.located).2.2.2.2

def read? (i : File.Image) (n r : Nat) : Option (OverflowPage i n r) :=
  let capacity := (Tree.overflowGeometry i).content
  (i.page? n).pbind fun v hv =>
    (v.be? 0 4).pbind fun link hl =>
      if h : 0 < r ∧ (link = 0 ↔ r ≤ capacity) then
        (Integrity.Overflow.slice v 4 (min r capacity)).pbind fun xs hx =>
          some ⟨v, link, xs, hv, h.1, h.2, v, hv, hl, hx⟩
      else none

@[simp] theorem reread (p : OverflowPage i n r) : read? i n r = some p := by
  obtain ⟨v, hv, hl, hx⟩ := p.step.fields
  cases Option.some.inj (hv.symm.trans p.located)
  simp only [read?, Option.pbind_some' p.located, Option.pbind_some' hl,
    dite_eq_left (And.intro p.step.positive p.step.terminal), Option.pbind_some' hx]

theorem readBoth (p : OverflowPage i n r) :
    Blob.ReadBoth (Blob.segment ⟨(n - 1) * i.header.pageSize, i.header.pageSize⟩) i p :=
  (Blob.readBoth_segment_iff _ i p).mpr
    ((Blob.readBoth_segment_iff _ i p.page).mp (File.Image.page?_readBoth p.located))

end OverflowPage

/-- Assemble a cell payload using the page and overflow geometry of the
same file. Check the declared size before following links. -/
def Local.payloadAt? (i : File.Image) (n index maxBytes : Nat) :
    Option Integrity.Overflow.Payload := do
  let p ← readImage? i n
  let c ← p.cell? index
  let v ← c.view.payload?
  if v.length ≤ maxBytes then
    v.readOverflow? (.ofBytes i.source) (Tree.overflowGeometry i) p.view.page
  else none

theorem Local.payloadAt?_iff (i : File.Image) (n index budget : Nat)
    (full : Integrity.Overflow.Payload) :
    payloadAt? i n index budget = some full ↔
      ∃ p, readImage? i n = some p ∧ ∃ c, p.cell? index = some c ∧
        ∃ v, c.view.payload? = some v ∧ v.length ≤ budget ∧
          v.readOverflow? (.ofBytes i.source) (Tree.overflowGeometry i) p.view.page = some full := by
  simp [payloadAt?, Option.bind_eq_some_iff, ite_eq_iff]

theorem Local.payloadAt?_bounded {i : File.Image} {n index budget : Nat}
    {full : Integrity.Overflow.Payload} (h : payloadAt? i n index budget = some full) :
    Blob.byteLength full ≤ budget := by
  obtain ⟨p, _, _, _, v, _, fits, read⟩ := (payloadAt?_iff _ _ _ _ _).mp h
  have usable : 480 ≤ i.header.usableSize := p.layout.1.1.usable
  exact (v.assembled_size (by change 0 < i.header.usableSize - 4; omega) read).le.trans fits

end Silmaril.Formats.Sqlite.BTree.Wire
