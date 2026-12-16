module

public import Silmaril.Dwarf.Package.Defs
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Package
open Silmaril.Dwarf.Package Silmaril.Dwarf.Wire

theorem candidates_iff (es : List Entry) (sig : Nat) (s : Section) (x : Entry) :
    x ∈ candidates es sig s ↔ x ∈ es ∧ x.signature = sig ∧ x.start.sectionId = s := by
  simp [candidates]

theorem absent_iff (sections : Section → Option ByteArray) (es : List Entry)
    (sig : Nat) (s : Section) :
    select sections es sig s = .ok none ↔ candidates es sig s = [] := by
  unfold select
  split <;> simp_all <;> grind

theorem select_iff (sections : Section → Option ByteArray) (es : List Entry)
    (sig : Nat) (s : Section) (body : Cursor) :
    select sections es sig s = .ok (some body) ↔
      ∃ x, candidates es sig s = [x] ∧ Cell sections x body := by
  constructor
  · unfold select
    split
    · simp
    · rename_i x hx
      split
      · simp
      · split
        · simp
        · rename_i start hs
          split
          · simp
          · rename_i b rest hb
            intro h
            cases h
            obtain ⟨ha, hp, _, _⟩ := (resolve_iff ..).mp hs
            obtain ⟨hd, hp', hl, _⟩ := (take_iff ..).mp hb
            exact ⟨x, hx, by omega, by rw [hd, ha], hp'.trans hp, by rw [hl, hp]⟩
    · simp
  · rintro ⟨x, hx, hn, hd, hp, hl⟩
    have hb := body.bounded
    let start : Cursor := ⟨body.data, body.pos, body.data.size, by omega, Nat.le_refl _⟩
    let rest : Cursor := ⟨body.data, body.limit, body.data.size, hb.2, Nat.le_refl _⟩
    have hs : resolve sections x.start = .ok start :=
      (resolve_iff ..).mpr ⟨hd, hp, rfl, by simp only [start]; omega⟩
    have hi : body.limit = start.pos + x.size := by simp [start, hp, hl]
    have ht := (take_iff x.size start body rest).mpr ⟨rfl, rfl, hi, rfl, rfl, hi⟩
    simp [select, hx, Nat.ne_of_gt hn, hs, ht]

theorem matchesBytes_iff (sections : Section → Option ByteArray) (es : List Entry)
    (sig : Nat) (s : Section) (expected : List UInt8) :
    matchesBytes sections es sig s expected = .ok true ↔
      ∃ body x, candidates es sig s = [x] ∧ Cell sections x body ∧ body.bytes = expected := by
  have he : matchesBytes sections es sig s expected = .ok true ↔
      ∃ body, select sections es sig s = .ok (some body) ∧ body.bytes = expected := by
    unfold matchesBytes
    cases select sections es sig s with
    | error _ => simp [Except.map]
    | ok result => cases result <;> simp [Except.map]
  rw [he]
  simp only [select_iff]
  grind

end Silmaril.Proofs.Dwarf.Package
end
