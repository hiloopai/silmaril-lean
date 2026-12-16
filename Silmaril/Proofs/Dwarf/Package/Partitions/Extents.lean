module

public import Silmaril.Dwarf.Package.Partitions.Defs
import Silmaril.Dwarf.Package.Index.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package.Partitions

open Silmaril.Dwarf Silmaril.Dwarf.Package
variable {es : List Entry} {limit pos : Nat} {src : Input} {d : Directory}
  {key : Key} {off absolute : Wire.Offset} {width : Nat}

theorem cover (h : Tiles es limit) (hp : pos < limit) :
    ∃ x ∈ es, x.Contains pos ∧ ∀ y ∈ es, y.Contains pos → y = x := by
  have existsCell : ∀ i, i < limit → ∃ x ∈ es, x.Contains i := by
    intro i
    induction i with
    | zero =>
      intro hl
      obtain ⟨x, hx, hz⟩ := h.2.2.2.1 hl
      exact ⟨x, hx, by simpa [Entry.Contains, Entry.stop, hz] using (h.1 _ hx).1⟩
    | succ i ih =>
      intro hl
      obtain ⟨x, hx, hi, he⟩ := ih (by omega)
      if k : i + 1 < x.stop then exact ⟨x, hx, by omega, k⟩
      else
        obtain ⟨y, hy, hstart⟩ := h.2.2.2.2 x hx (by omega)
        have hs := (h.1 _ hy).1
        exact ⟨y, hy, by omega, by unfold Entry.stop; omega⟩
  obtain ⟨x, hx, hc⟩ := existsCell pos hp
  refine ⟨x, hx, hc, ?_⟩
  intro y hy hyc
  by_cases ne : y = x
  · exact ne
  have hd := h.2.2.1 y hy x hx ne
  unfold Entry.Contains at hc hyc
  omega

theorem checked (h : directory src = .ok d) : d.Encoded src := by
  unfold directory at h
  cases hc : Package.Index.decode .cu src.endian src.cuIndex with
  | error e => simp [hc, bind, Except.bind] at h
  | ok cu =>
    have hu := Package.Index.decode_sound hc
    cases ht : src.tuIndex with
    | none =>
      simp [hc, ht, bind, Except.bind, pure, Except.pure] at h
      split at h
      · cases Except.ok.inj h
        simp_all [Directory.Encoded]
      · contradiction
    | some data =>
      cases hd : Package.Index.decode .tu src.endian data with
      | error e => simp [hc, ht, hd, bind, Except.bind] at h
      | ok tu =>
        have hv := Package.Index.decode_sound hd
        simp [hc, ht, hd, bind, Except.bind, pure, Except.pure] at h
        split at h
        · cases Except.ok.inj h
          simp_all [Directory.Encoded]
        · contradiction

theorem cell {s : Wire.Section} {x : Entry} :
    d.cell? key s = some x ↔ candidates (d.index key.kind).entries key.signature s = [x] := by
  unfold Directory.cell?
  split <;> grind

theorem translate :
    d.translate? key off width = some absolute ↔
      ∃ x, candidates (d.index key.kind).entries key.signature off.sectionId = [x] ∧
        0 < width ∧ off.value + width ≤ x.size ∧
        absolute = ⟨off.sectionId, x.start.value + off.value⟩ := by
  simp [Directory.translate?, bind, Option.bind_eq_some_iff, guard, ← cell]
  grind

theorem partition {s : Wire.Section} {sections : Sections} {bs : ByteArray} (h : s ≠ .str) :
    d.partition key sections s = some bs ↔ ∃ x data, d.cell? key s = some x ∧
      sections s = some data ∧ 0 < x.size ∧ x.stop ≤ data.size ∧
      bs = data.extract x.start.value x.stop := by
  simp [Directory.partition, h, bind, Option.bind_eq_some_iff, guard]
  grind

end Silmaril.Proofs.Dwarf.Package.Partitions
