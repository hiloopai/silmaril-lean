module

public import Silmaril.Formats.Rasl.Url.Defs
import Silmaril.Proofs.Formats.Rasl.Url

/-! Laws of the URL profile's preprocessing, splitting and percent-coding. -/

@[expose] public section

namespace Silmaril.Formats.Rasl.Url

/-- Input without C0 controls or spaces is unchanged by preprocessing. -/
theorem preprocess_of_forall {xs : List Char} (h : ∀ x ∈ xs, isC0ControlOrSpace x = false) :
    preprocess xs = xs := Proofs.Formats.Rasl.Url.preprocess_of_forall h

/-- Splitting at the first `c` of `before ++ c :: after`, when `before` has no `c`. -/
theorem splitFirst_append_cons {α : Type} [BEq α] [LawfulBEq α] {c : α} {before after : List α}
    (h : ∀ x ∈ before, x ≠ c) : splitFirst c (before ++ c :: after) = (before, some after) :=
  Proofs.Formats.Rasl.Url.splitFirst_append_cons h

/-- Percent-encoding leaves characters outside the set unchanged. -/
theorem percentEncode_of_forall {inSet : Char → Bool} {xs : List Char}
    (h : ∀ x ∈ xs, inSet x = false) : percentEncode inSet xs = xs :=
  Proofs.Formats.Rasl.Url.percentEncode_of_forall h

/-- Percent-decoding leaves bytes without `%` unchanged. -/
theorem percentDecode_of_not_mem {xs : List UInt8} (h : ∀ x ∈ xs, x ≠ 0x25) :
    percentDecode xs = xs := Proofs.Formats.Rasl.Url.percentDecode_of_not_mem h

end Silmaril.Formats.Rasl.Url
