module

public import Silmaril.Formats.W3CDateTime.Defs
import Mathlib.Data.List.TakeDrop

public section

namespace Silmaril.Proofs.Formats.W3CDateTime

open Silmaril.Formats.W3CDateTime
open Silmaril.Formats.W3CDateTime.Internal

private theorem span_join (input : List Char) :
    (input.span Char.isDigit).1 ++ (input.span Char.isDigit).2 = input := by
  rw [List.span_eq_takeWhile_dropWhile]
  exact List.takeWhile_append_dropWhile

theorem span_zone (digits : List Char) (zone : Zone) (valid : digits.all Char.isDigit = true) :
    (digits ++ zoneChars zone).span Char.isDigit = (digits, zoneChars zone) := by
  have all := List.all_eq_true.mp valid
  rw [List.span_eq_takeWhile_dropWhile, List.takeWhile_append_of_pos all,
    List.dropWhile_append_of_pos all]
  cases zone <;> simp [zoneChars, Char.isDigit]

private theorem scanZone_sound {input : List Char} {zone : Zone}
    (parsed : scanZone input = some zone) : input = zoneChars zone := by
  unfold scanZone at parsed
  split at parsed <;> first | contradiction | cases Option.some.inj parsed; rfl

@[simp] theorem scanZone_chars (zone : Zone) : scanZone (zoneChars zone) = some zone := by
  rcases zone with _ | ⟨⟨h₁, h₂⟩, ⟨m₁, m₂⟩⟩ | ⟨⟨h₁, h₂⟩, ⟨m₁, m₂⟩⟩ <;> rfl

private theorem scanSeconds_sound {input : List Char} {seconds : Seconds} {zone : Zone}
    (parsed : scanSeconds input = some (seconds, zone)) :
    input = secondChars seconds ++ zoneChars zone := by
  unfold scanSeconds at parsed
  split at parsed
  next s₁ s₂ rest =>
    obtain ⟨parsedZone, hz, same⟩ := Option.map_eq_some_iff.mp parsed
    cases same
    simpa only [secondChars, Field2.chars, List.cons_append, List.nil_append,
      List.cons.injEq, true_and, List.span, ← scanZone_sound hz] using (span_join rest).symm
  next s₁ s₂ rest _ =>
    obtain ⟨parsedZone, hz, same⟩ := Option.map_eq_some_iff.mp parsed
    cases same
    simp [secondChars, Field2.chars, ← scanZone_sound hz]
  next rest _ _ =>
    obtain ⟨parsedZone, hz, same⟩ := Option.map_eq_some_iff.mp parsed
    cases same
    simpa [secondChars] using scanZone_sound hz

private theorem scanSeconds_chars (seconds : Seconds) (zone : Zone)
    (valid : seconds.digits.all Char.isDigit = true) :
    scanSeconds (secondChars seconds ++ zoneChars zone) = some (seconds, zone) := by
  rcases seconds with _ | ⟨s₁, s₂⟩ | ⟨⟨s₁, s₂⟩, digits⟩
  · cases zone <;> simp [secondChars, zoneChars, scanSeconds] <;>
      first | exact scanZone_chars .z | exact scanZone_chars (.ahead _) | exact scanZone_chars (.behind _)
  · cases zone <;> simp [secondChars, Field2.chars, zoneChars, scanSeconds] <;>
      first | exact scanZone_chars .z | exact scanZone_chars (.ahead _) | exact scanZone_chars (.behind _)
  · change digits.all Char.isDigit = true at valid
    change ((scanZone ((digits ++ zoneChars zone).span Char.isDigit).2).map fun found =>
      (Seconds.fraction ⟨s₁, s₂⟩ ((digits ++ zoneChars zone).span Char.isDigit).1, found)) = _
    rw [span_zone digits zone valid]
    simp

private theorem scan_sound {input : List Char} {value : Value}
    (parsed : scan input = some value) : input = chars value := by
  unfold scan at parsed
  split at parsed
  · cases Option.some.inj parsed; rfl
  · cases Option.some.inj parsed; rfl
  · split at parsed
    · cases Option.some.inj parsed; rfl
    · obtain ⟨⟨seconds, zone⟩, hs, same⟩ := Option.map_eq_some_iff.mp parsed
      cases same
      simp [chars, dateChars, monthChars, minuteChars, Field4.chars, Field2.chars,
        ← scanSeconds_sound hs]
    · contradiction
  · contradiction

private theorem scan_chars {value : Value} (valid : value.Digits) :
    scan (chars value) = some value := by
  rcases value with ⟨y₁, y₂, y₃, y₄⟩ | ⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩ |
    ⟨⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩, ⟨d₁, d₂⟩⟩ |
    ⟨⟨⟨⟨y₁, y₂, y₃, y₄⟩, ⟨m₁, m₂⟩⟩, ⟨d₁, d₂⟩⟩, ⟨⟨h₁, h₂⟩, ⟨m₃, m₄⟩⟩, seconds, zone⟩
  · rfl
  · rfl
  · rfl
  · have digits : seconds.digits.all Char.isDigit = true := by
      cases seconds with
      | omitted | whole => rfl
      | fraction second digits =>
        exact (valid digits (by simp [digitFields, secondDigits])).2
    simp [chars, dateChars, monthChars, minuteChars, Field4.chars, Field2.chars,
      scan, scanSeconds_chars seconds zone digits]

theorem parse_admits {context : Context} {input : String} {value : Value} :
    parse? context input = some value ↔ Admits context input value := by
  simp only [parse?, Option.filter_eq_some_iff, checked, Bool.and_eq_true,
    decide_eq_true_eq, Admits, Spells]
  constructor
  · rintro ⟨parsed, ⟨digits, valid⟩, policy⟩
    exact ⟨⟨scan_sound parsed, digits⟩, valid, policy⟩
  · rintro ⟨⟨spelling, digits⟩, valid, policy⟩
    exact ⟨spelling ▸ scan_chars digits, ⟨digits, valid⟩, policy⟩

theorem render_admits {context : Context} {input : String} {value : Value} :
    render? context value = some input ↔ Admits context input value := by
  unfold render?
  split <;> rename_i check
  · simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at check
    simp [Admits, Spells, check.1.1, check.1.2, check.2,
      ← String.toList_inj, eq_comm]
  · simp only [reduceCtorEq, false_iff]
    intro ⟨⟨_, digits⟩, valid, policy⟩
    exact check (by simp [checked, digits, valid, policy])

end Silmaril.Proofs.Formats.W3CDateTime
