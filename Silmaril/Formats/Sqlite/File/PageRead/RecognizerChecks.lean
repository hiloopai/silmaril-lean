module

import Silmaril.Formats.Sqlite.File.Header.Raw.Thms
import Silmaril.Formats.Sqlite.File.PageRead.Thms
import Silmaril.Prelude.Recognizer.Thms

/-! # Applications of recognizer profiles to pure SQLite reads -/

namespace Silmaril.Formats.Sqlite.File

open Silmaril.Recognizer Header

private def prefixBytes (view : View) (h : Raw) : Prop :=
  PageRead.readExact? view 0 100 = some h.encode.data.toList

-- Check the existing header recognizer against the geometry-free byte observation.
private theorem prefix_spec :
    SoundOn (fun v : View => 100 ≤ v.length) prefixBytes Raw.read? ∧
    CompleteOn (fun v : View => 100 ≤ v.length) prefixBytes Raw.read? := by
  apply sound_complete_iff.mpr
  intro v hv h
  rw [Raw.read?_iff, prefixBytes, PageRead.readExact?_eq_some_iff]
  have hl : h.encode.data.toList.length = 100 := h.size
  change (100 ≤ v.length ∧ _) ↔ _
  simp only [hv, hl, true_and, Nat.zero_add, ← PageRead.byteArray_byte_eq]
  rfl

-- Independently restricted header profiles can be joined and then projected to
-- a single field. The other header bytes need not be recoverable from this field.
example {ι : Type} (Ps : ι → Profile prefixBytes) :
    FunctionalOn (fun v : View => 100 ≤ v.length)
      (Profile.project (fun h : Raw => h.slot .pageSize) (⨆ i, Ps i)).val :=
  (Profile.functionalOn (⨆ i, Ps i) prefix_spec.2.functionalOn).project _

-- Independent implementations of the same spec agree across equivalent sources.
example {α β γ : Type} [PageRead.Source α] [PageRead.LawfulSource α] [PageRead.Source β]
    (size : Nat) (a : α) (b : β) [e : PageRead.Equivalent size a b]
    (R : PageRead → γ → Prop) (p q : PageRead → Option γ)
    (hp : SoundOn (PageRead.Consistent size) R p ∧ CompleteOn (PageRead.Consistent size) R p)
    (hq : SoundOn (PageRead.Consistent size) R q ∧ CompleteOn (PageRead.Consistent size) R q) :
    p (PageRead.Source.pages size a) = q (PageRead.Source.pages size b) :=
  (agree_on hp hq (PageRead.consistent a size)).trans (e.equiv.transport q)

end Silmaril.Formats.Sqlite.File
