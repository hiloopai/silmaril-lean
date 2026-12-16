module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Payload.Fields

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor Endian)

variable {c rest : Cursor} {f g fuel : Nat}

private theorem progress (h : Unsigned c f rest) : rest.remaining < c.remaining := by
  obtain ⟨_, ds, ⟨_, _, _, lim, pos⟩, _⟩ := h
  have sz : 0 < ds.size := by cases ds <;> simp [Wire.Leb.size]
  have := rest.bounded.1
  unfold Cursor.remaining
  omega

private theorem selectors_sound (ok : Read.actualForm.go fuel f c = .ok (g, rest)) :
    Selectors f c g rest := by
  induction fuel generalizing c f with
  | zero =>
    rw [Read.actualForm.go] at ok
    split at ok
    · contradiction
    · cases ok; exact .done (by assumption)
  | succ n ih =>
    rw [Read.actualForm.go] at ok
    split at ok
    · subst f
      split at ok
      · contradiction
      · exact .next ((Wire.uleb_iff ..).mp (by assumption)) (ih ok)
    · cases ok; exact .done (by assumption)

private theorem selectors_complete (hs : Selectors f c g rest) (hn : c.remaining ≤ fuel) :
    Read.actualForm.go fuel f c = .ok (g, rest) := by
  induction hs generalizing fuel with
  | done hf => cases fuel <;> simp only [Read.actualForm.go, hf, ↓reduceIte]
  | next sel _ ih =>
    have lt := progress sel
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Read.actualForm.go, ite_eq_left rfl, (Wire.uleb_iff ..).mpr sel]
      exact ih (by omega)

theorem actualForm_iff : Read.actualForm f c = .ok (g, rest) ↔ Selectors f c g rest :=
  ⟨selectors_sound, fun hs => selectors_complete hs (Nat.le_refl _)⟩

theorem readAttribute_iff {e : Endian} {h : Header} {s : Spec} {a : Attribute} :
    Read.readAttribute e h s c = .ok (a, rest) ↔ AttributeBytes e h s c a rest := by
  unfold Read.readAttribute AttributeBytes
  by_cases spec : s.implicitValue.isSome = (s.form == 0x21)
  · simp only [spec, beq_self_eq_true, ↓reduceIte, true_and, bind_iff, actualForm_iff]
    constructor
    · rintro ⟨f, mid, sel, ok⟩
      split at ok
      · contradiction
      · rename_i known
        obtain ⟨v, stop, val, result⟩ := bind_iff.mp ok
        obtain ⟨rfl, rfl⟩ := pure_iff.mp result
        obtain ⟨l, hl, bytes⟩ := value_iff.mp val
        exact ⟨rfl, Bool.eq_false_iff.mpr known, mid, l, sel, hl, bytes⟩
    · rintro ⟨name, known, mid, l, sel, hl, bytes⟩
      refine ⟨a.form, mid, sel, ?_⟩
      simp only [known, Bool.false_eq_true, ↓reduceIte]
      apply bind_iff.mpr
      exact ⟨a.value, rest, value_iff.mpr ⟨l, hl, bytes⟩, by rw [← name]; rfl⟩
  · simp only [beq_iff_eq, spec, ↓reduceIte, false_and, iff_false]
    intro bad; contradiction

theorem directImplicit {e : Endian} {h : Header} (v5 : h.version = .v5)
    (name : Nat) (n : Int) (c : Cursor) :
    Read.readAttribute e h ⟨name, 0x21, some n⟩ c = .ok (⟨name, 0x21, .signed n⟩, c) := by
  apply readAttribute_iff.mpr
  exact ⟨rfl, rfl, by rw [v5]; rfl, c, .empty (.signed n), .done (by simp), rfl, rfl, rfl⟩

theorem indirectImplicit_iff {e : Endian} {h : Header} (v5 : h.version = .v5)
    (name : Nat) (n : Int) :
    Read.readAttribute e h ⟨name, 0x16, none⟩ c = .ok (⟨name, 0x21, .signed n⟩, rest) ↔
      ∃ mid, Selectors 0x16 c 0x21 mid ∧ Signed mid n rest := by
  rw [readAttribute_iff]
  constructor
  · rintro ⟨_, _, _, mid, l, sel, hl, body⟩
    change some Layout.signedLeb = some l at hl
    cases hl
    obtain ⟨m, bytes, eq⟩ := body
    cases eq
    exact ⟨mid, sel, bytes⟩
  · rintro ⟨mid, sel, bytes⟩
    exact ⟨rfl, rfl, by rw [v5]; rfl, mid, .signedLeb, sel, rfl, n, bytes, rfl⟩

end Silmaril.Proofs.Dwarf.Info.Payload
