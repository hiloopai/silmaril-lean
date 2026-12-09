module

public import Silmaril.Formats.Compression.Lossless.Total.Defs

public section

namespace Silmaril.Proofs.Formats.Compression.Lossless.Compose

open Silmaril.Formats.Compression
open Silmaril.Formats.Compression.Lossless

universe u

variable {α : Type u}

theorem andThen_lawful {R : Rel α} {C : Rel Bytes} (lr : R.Lawful) (lc : C.Lawful) :
    (R.andThen C).Lawful := by
  rintro x y stored ⟨mid, hc, hx⟩ ⟨mid', hc', hy⟩
  have same : mid = mid' := lc hc hc'
  subst same
  exact lr hx hy

theorem andThen_identity (R : Rel α) : R.andThen Rel.identity = R := by
  funext stored x
  apply propext
  constructor
  · rintro ⟨mid, rfl, h⟩; exact h
  · intro h; exact ⟨stored, rfl, h⟩

theorem identity_andThen (C : Rel Bytes) : Rel.identity.andThen C = C := by
  funext stored x
  apply propext
  constructor
  · rintro ⟨mid, h, rfl⟩; exact h
  · intro h; exact ⟨x, h, rfl⟩

theorem andThen_assoc (R : Rel α) (C D : Rel Bytes) :
    (R.andThen C).andThen D = R.andThen (C.andThen D) := by
  funext stored x
  apply propext
  constructor
  · rintro ⟨m, hd, n, hc, hr⟩; exact ⟨n, ⟨m, hd, hc⟩, hr⟩
  · rintro ⟨n, ⟨m, hd, hc⟩, hr⟩; exact ⟨m, hd, n, hc, hr⟩

theorem andThen_mono {R R' : Rel α} {C C' : Rel Bytes} (hr : R ≤ R') (hc : C ≤ C') :
    R.andThen C ≤ R'.andThen C' := by
  rintro stored x ⟨mid, h, h'⟩
  exact ⟨mid, hc _ _ h, hr _ _ h'⟩

theorem andThen_total {R : Rel α} {C : Rel Bytes} (tr : R.Total) (tc : C.Total) : (R.andThen C).Total := by
  intro x
  obtain ⟨mid, hr⟩ := tr x
  obtain ⟨stored, hc⟩ := tc mid
  exact ⟨stored, mid, hc, hr⟩

theorem identity_total : Rel.identity.Total := fun x => ⟨x, rfl⟩

end Silmaril.Proofs.Formats.Compression.Lossless.Compose
