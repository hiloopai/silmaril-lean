module

public import Silmaril.Prelude.Span.Defs
import Silmaril.Proofs.Prelude.Span.Coordinates

public section

namespace Silmaril.Span

open Silmaril.Proofs.Prelude.Span

theorem ofBounds_eq_none_iff {start stop : Nat} :
    ofBounds start stop = none ↔ stop < start := by
  simp [ofBounds]

theorem ofBounds_eq_some_iff {start stop : Nat} {span : Span} :
    ofBounds start stop = some span ↔ span.start = start ∧ span.stop = stop :=
  Silmaril.Proofs.Prelude.Span.ofBounds_eq_some_iff

theorem reconstruct_eq_none_iff {relative parent : Span} :
    relative.reconstruct parent = none ↔ ¬ relative.Fits parent.length := by
  simp [reconstruct]

theorem reconstruct_eq_some_iff {relative parent child : Span} :
    relative.reconstruct parent = some child ↔
      relative.Fits parent.length ∧ child.start = parent.start + relative.start ∧
        child.length = relative.length :=
  relative_reconstruct_eq_some_iff

theorem erase_eq_none_iff {parent child : Span} :
    erase parent child = none ↔ ¬ child.Within parent := by
  simp [erase]

theorem erase_eq_some_iff {relative parent child : Span} :
    erase parent child = some relative ↔
      child.Within parent ∧ relative.start = child.start - parent.start ∧
        relative.length = child.length :=
  relative_erase_eq_some_iff

theorem within_of_reconstruct {relative parent child : Span}
    (h : relative.reconstruct parent = some child) : child.Within parent :=
  relative_within h

theorem reconstruct_erase {parent child : Span} (h : child.Within parent) :
    (erase parent child).bind (·.reconstruct parent) = some child :=
  relative_reconstruct_erase h

theorem erase_reconstruct {parent relative : Span} (h : relative.Fits parent.length) :
    (relative.reconstruct parent).bind (erase parent) = some relative :=
  relative_erase_reconstruct h

namespace SignedRelative

theorem reconstruct_eq_none_iff {span : SignedRelative} {parentStart : Nat} :
    span.reconstruct parentStart = none ↔ (parentStart : Int) + span.offset < 0 :=
  signed_reconstruct_eq_none_iff

theorem reconstruct_eq_some_iff {span : SignedRelative} {parentStart : Nat} {child : Span} :
    span.reconstruct parentStart = some child ↔
      (child.start : Int) = (parentStart : Int) + span.offset ∧ child.length = span.length :=
  signed_reconstruct_eq_some_iff

theorem fits_iff {span : SignedRelative} {parentStart limit : Nat} :
    span.Fits parentStart limit ↔
      ∃ child, span.reconstruct parentStart = some child ∧ child.Fits limit :=
  signed_fits_iff

theorem reconstruct_erase (parentStart : Nat) (child : Span) :
    (erase parentStart child).reconstruct parentStart = some child :=
  signed_reconstruct_erase parentStart child

theorem erase_reconstruct {span : SignedRelative} {parentStart : Nat} {child : Span}
    (h : span.reconstruct parentStart = some child) : erase parentStart child = span :=
  signed_erase_reconstruct h

end SignedRelative

namespace EndRelative

theorem reconstruct_eq_none_iff {span : EndRelative} {parent : Span} :
    span.reconstruct parent = none ↔ (parent.stop : Int) + span.offset < 0 :=
  SignedRelative.reconstruct_eq_none_iff (span := ⟨span.offset, span.length⟩)

theorem reconstruct_eq_some_iff {span : EndRelative} {parent child : Span} :
    span.reconstruct parent = some child ↔
      (child.start : Int) = (parent.stop : Int) + span.offset ∧ child.length = span.length :=
  SignedRelative.reconstruct_eq_some_iff (span := ⟨span.offset, span.length⟩)

theorem fits_iff {span : EndRelative} {parent : Span} {limit : Nat} :
    span.Fits parent limit ↔ ∃ child, span.reconstruct parent = some child ∧ child.Fits limit :=
  SignedRelative.fits_iff (span := ⟨span.offset, span.length⟩)

theorem reconstruct_erase (parent child : Span) :
    (erase parent child).reconstruct parent = some child :=
  SignedRelative.reconstruct_erase parent.stop child

theorem erase_reconstruct {span : EndRelative} {parent child : Span}
    (h : span.reconstruct parent = some child) : erase parent child = span :=
  end_erase_reconstruct h

end EndRelative

end Silmaril.Span
