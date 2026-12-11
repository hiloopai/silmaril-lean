module

public import Silmaril.Formats.Sqlite.File.Header.Count.Defs

public section
open Silmaril.Formats Silmaril.Formats.Sqlite.File Silmaril.Formats.Sqlite.File.Header
namespace Silmaril.Proofs.Formats.Sqlite.File.Header.Count

universe u

private theorem reject {α : Type} (p : Prop) [Decidable p] (o : Option α) (a : α) :
    (if p then none else o) = some a ↔ ¬p ∧ o = some a := by
  split <;> simp_all

private theorem byte_lt {V : Type u} [View.Ops V] (v : V) (i n : Nat)
    (e : View.readBE? v i 1 = some n) : n < 256 := by
  simp [View.readBE?, List.range_succ] at e
  cases b : View.byte? v i <;> simp_all
  rename_i x
  have := UInt8.toNat_lt x
  omega

theorem read?_fixed {V : Type u} [View.Ops V] (v : V) (h : Header)
    (parsed : Header.read? v = some h) :
    (∀ i < 16, View.byte? v i = headerMagic[i]?) ∧
      View.readBE? v 21 3 = some (64 * 65536 + 32 * 256 + 32) := by
  simp only [Header.read?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    reject, Option.pure_def, Option.some.injEq] at parsed
  obtain ⟨_, magic, _, _, _, _, _, _, _, _, _, a, ha, x, hx, y, hy, ok, _⟩ := parsed
  simp at magic ok
  refine ⟨magic, ?_⟩
  simp [View.readBE?, List.range_succ] at ha hx hy ⊢
  simp only [Option.bind_eq_some_iff, Option.some.injEq] at hx hy
  obtain ⟨_, ex, vx⟩ := hx
  obtain ⟨_, ey, vy⟩ := hy
  simp [ha, ex, ey, vx, vy, ok.1.1, ok.1.2, ok.2]

theorem read?_geometry {V : Type u} [View.Ops V] (v : V) (h : Header)
    (e : Header.read? v = some h) : h.ValidGeometry := by
  simp only [Header.read?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    reject, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, _, sz, _, w, _, r, _, b, hb, ok, rest⟩ := e
  have bound := byte_lt v 20 b hb
  simp at ok
  unfold ValidGeometry usableSize
  grind

theorem counts?_iff (h : Header) (extent logical physical : Nat) :
    h.counts? extent = some (logical, physical) ↔ h.Counts extent logical physical := by
  unfold counts? Counts
  constructor
  · intro e
    dsimp only at e
    split at e
    · rename_i accepted
      have id := Nat.mod_add_div extent h.pageSize
      rw [Nat.mul_comm] at id
      grind
    · contradiction
  · rintro ⟨hg, rfl, rfl, bounds⟩
    have pos : 0 < h.pageSize := by
      have := hg.2.2
      unfold usableSize at this
      omega
    simp [Nat.mul_div_cancel _ pos, hg, bounds]

theorem parse?_iff (b : Bytes) (image : Image) :
    parse? b = some image ↔
      b = image.source ∧ parseHeader? b = some image.header ∧
        image.header.Counts b.length image.pageCount image.physicalPageCount := by
  rcases image with ⟨source, header, logical, physical⟩
  simp only [← counts?_iff, parse?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    reject, Option.some.injEq, Image.mk.injEq]
  cases e : parseHeader? b with
  | none => simp
  | some h =>
    have hg := read?_geometry (View.ofBytes b) h e
    have reserved : h.reserved ≤ h.pageSize := by
      have := hg.2.2
      unfold usableSize at this
      omega
    by_cases same : h = header
    · subst header
      simp [counts?, effectiveCount, hg, reserved]
      grind
    · simp [same]

theorem read?_fields {V : Type u} [View.Ops V] (v : V) (h : Header)
    (e : Header.read? v = some h) :
    (View.readBE? v 16 2).map (fun n => if n = 1 then 65536 else n) = some h.pageSize ∧
    View.readBE? v 20 1 = some h.reserved ∧ View.readBE? v 24 4 = some h.changeCounter ∧
    View.readBE? v 28 4 = some h.rawPageCount ∧ View.readBE? v 32 4 = some h.freelistTrunk ∧
    View.readBE? v 36 4 = some h.freelistCount ∧ View.readBE? v 92 4 = some h.versionValidFor := by
  simp only [Header.read?, Option.bind_eq_bind, Option.bind_eq_some_iff,
    reject, Option.pure_def, Option.some.injEq] at e
  grind

theorem page?_isSome (image : Image)
    (counts : image.header.Counts image.source.length image.pageCount image.physicalPageCount)
    (number : Nat) : (image.page? number).isSome ↔ 0 < number ∧ number ≤ image.pageCount := by
  by_cases dom : 0 < number ∧ number ≤ image.pageCount
  · have le := Nat.mul_le_mul_right image.header.pageSize
      (Nat.le_trans dom.2 counts.2.2.2.2.1)
    have fits : (number - 1) * image.header.pageSize + image.header.pageSize ≤ image.source.length := by
      rw [← Nat.succ_mul, show (number - 1).succ = number by omega, counts.2.1]
      exact le
    simp [Image.page?, View.sub?, View.ofBytes, fits, dom, Nat.ne_of_gt dom.1]
  · have : number = 0 ∨ image.pageCount < number := by omega
    simp [Image.page?, this, dom]

end Silmaril.Proofs.Formats.Sqlite.File.Header.Count
