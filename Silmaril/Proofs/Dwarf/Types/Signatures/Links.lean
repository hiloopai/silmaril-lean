module

public import Silmaril.Dwarf.Types.Signatures.Links
import Silmaril.Dwarf.Info.Thms

public section
namespace Silmaril.Proofs.Dwarf.Types.Signatures

open Silmaril.Dwarf Silmaril.Dwarf.Types.Signatures

theorem extract {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : x >>= f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem names {c : Context} {d t : Info.Target} (h : namesAgree c d t = .ok ()) :
    NamesMatch c d t := by
  intro a ha
  unfold namesAgree at h
  rw [ha] at h
  dsimp only at h
  split at h
  next b hb =>
    obtain ⟨lhs, hl, h⟩ := extract h
    obtain ⟨rhs, hr, h⟩ := extract h
    obtain ⟨left, hleft, h⟩ := extract h
    obtain ⟨right, hright, h⟩ := extract h
    split at h
    next he =>
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨b, lhs, left, hb, Info.string_sound hl, Info.string_sound hr, hleft, hright⟩
    next => cases h
  next => cases h

theorem resolved {c : Context} {src : Info.UnitId} {ref : Info.Reference} {t : Info.Target}
    (h : c.resolveType src ref = .ok t) : Linked c src ref t := by
  unfold Context.resolveType at h
  obtain ⟨d, hd, h⟩ := extract h
  dsimp only at h
  split at h
  next a ha =>
    split at h
    next sig hr =>
      obtain ⟨target, ht, h⟩ := extract h
      split at h
      next hc =>
        obtain ⟨_, hn, h⟩ := extract h
        cases Except.ok.inj h
        exact .declaration (Info.resolve_iff.mp hd) ha hr (Info.resolve_iff.mp ht) hc (names hn)
      next => cases h
    next => cases h
  next ha =>
    cases Except.ok.inj h
    apply Linked.direct (Info.resolve_iff.mp hd)
    cases he : t.die.attribute 0x69 with
    | none => rfl
    | some a => exact (ha a he).elim

end Silmaril.Proofs.Dwarf.Types.Signatures
