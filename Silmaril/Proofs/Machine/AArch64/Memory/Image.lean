module

public import Silmaril.Machine.AArch64.Memory.Image.Defs

/-!
# AArch64 memory images: proofs

Proofs for `Silmaril.Machine.AArch64.Memory.Image.Thms`.

Method. `Image.bytes` installs the blocks with `Memory.install`, the first block of the list
last. So for the first block `(base, block)` and an address there are three cases, and they
are the three cases of `Image.get?`:

* `base ≤ address` and `address - base < block.length`: the block covers the address.
  `Memory.install_get` gives the byte `block[address - base]`.
* `base ≤ address` and `block.length ≤ address - base`: the address is past the block.
* `address < base`: the address is before the block.

In the last two cases `Memory.install_outside` says the block changes nothing at the
address, and the induction hypothesis answers for the rest of the image. This is
`bytes_get?`.

`readBacking_bytes` follows by induction on the number of bytes: `Memory.readBacking` and
`Image.read` have the same recursion, and `bytes_get?` relates the lookups.

`backs_iff`: `Image.backs` tests the addresses `region.base + offset` for
`offset < region.size`, and these are exactly the addresses the region contains; `bytes_get?`
turns the list lookup into the lookup in the hash map. `wellFormed_iff`: the four conjuncts
of `Image.wellFormed` are the four fields of `Memory.WellFormed`, the last by `backs_iff`.
-/

@[expose] public section

namespace Silmaril.Proofs.Machine.AArch64.Memory.Image

open Silmaril.Machine.AArch64

/-- The hash map of an image and the list lookup give the same byte at every address. -/
theorem bytes_get? (image : Image) (address : Nat) :
    image.bytes.get? address = image.get? address := by
  induction image with
  | nil => simp [Image.bytes, Image.get?]
  | cons head rest ih =>
    obtain ⟨base, block⟩ := head
    rw [Image.bytes, Image.get?]
    by_cases from_base : base ≤ address
    · rw [ite_eq_left from_base]
      by_cases covered : address - base < block.length
      · have found := Silmaril.Process.Memory.install_get (Image.bytes rest) base block
          (address - base) covered
        rw [show base + (address - base) = address by omega] at found
        rw [found, List.getElem?_eq_getElem covered, Option.some_or]
      · rw [Silmaril.Process.Memory.install_outside _ _ _ _ (by omega), ih,
          List.getElem?_eq_none (by omega), Option.none_or]
    · rw [ite_eq_right from_base, Silmaril.Process.Memory.install_outside _ _ _ _ (by omega), ih]

/-- Reading the hash map of an image byte by byte is reading the image by list lookup. -/
theorem readBacking_bytes (image : Image) (address n : Nat) :
    Silmaril.Process.Memory.readBacking image.bytes address n = image.read address n := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih => rw [Silmaril.Process.Memory.readBacking, Image.read, bytes_get?, ih]

/-- `Image.backs` holds exactly when every byte a region maps has a value in the hash map of
the image. -/
theorem backs_iff (regions : List Silmaril.Process.Region) (image : Image) :
    Image.backs regions image = true ↔
      ∀ region ∈ regions, ∀ address, region.Contains address →
        (image.bytes.get? address).isSome = true := by
  simp only [Image.backs, List.all_eq_true, List.mem_range, bytes_get?]
  constructor
  · intro backed region member address contained
    obtain ⟨from_base, before_end⟩ := contained
    have found := backed region member (address - region.base) (by omega)
    rwa [show region.base + (address - region.base) = address by omega] at found
  · intro backed region member offset bound
    exact backed region member (region.base + offset) ⟨by omega, by omega⟩

/-- The check `Image.wellFormed` is `true` exactly when the memory of the image is
well-formed. -/
theorem wellFormed_iff {granularity : Nat} {regions : List Silmaril.Process.Region}
    {image : Image} :
    Image.wellFormed granularity regions image = true ↔
      (Image.memory regions image).WellFormed granularity := by
  simp only [Image.wellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, backs_iff]
  constructor
  · rintro ⟨⟨⟨positive, valid⟩, disjoint⟩, backed⟩
    exact ⟨positive, valid, disjoint, backed⟩
  · rintro ⟨positive, valid, disjoint, backed⟩
    exact ⟨⟨⟨positive, valid⟩, disjoint⟩, backed⟩

end Silmaril.Proofs.Machine.AArch64.Memory.Image
