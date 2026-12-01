module

public import Silmaril.Formats.Email.IMF.Wire.Framing

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Wire

open Silmaril.Formats.Email.IMF
open FieldValues Message _root_.Silmaril.Formats.Email.IMF.Wire

private theorem splitAux_wire (acc src : Octets) :
    (splitAux acc src).wire = acc.reverse ++ src := by
  fun_induction splitAux acc src <;>
    simp_all [Lines.wire, List.append_assoc]
  assumption

private theorem firstField_wire {line : Octets} {f : RawField} (h : firstField? line = some f) :
    f.wire = line ++ [13, 10] := by
  unfold firstField? at h
  split at h <;> simp_all
  rename_i body he
  simp only [guard] at h
  split at h <;> simp_all
  subst f
  simp only [RawField.wire, List.takeWhile_append_dropWhile]
  have cut := List.takeWhile_append_dropWhile (p := fun x : UInt8 => x != 58) (l := line)
  rw [he] at cut
  simpa [List.append_assoc] using congrArg (· ++ [13, 10]) cut

private def previous (fs : List RawField) := fs.reverse.flatMap RawField.wire

private theorem pushLine_wire {line : Octets} {before after : List RawField}
    (h : pushLine? line before = some after) :
    previous after = previous before ++ line ++ [13, 10] := by
  unfold pushLine? at h
  split at h
  · cases before with
    | nil => contradiction
    | cons f fs =>
      simp at h
      subst after
      simp [previous, RawField.wire, List.append_assoc]
  · cases he : firstField? line with
    | none => simp [he] at h
    | some f =>
      simp [he] at h
      subst after
      simp [previous, firstField_wire he, List.append_assoc]

private theorem section_wire (last : Octets) (lines : List Octets) (rev : List RawField)
    {f : Frame} (h : readSection last rev lines = some f) :
    f.wire = previous rev ++ (Lines.mk lines last).wire := by
  induction lines generalizing rev with
  | nil =>
    cases last <;> simp [readSection] at h
    subst f
    simp [Frame.wire, previous, Lines.wire]
  | cons line rest ih =>
    cases line with
    | nil =>
      simp [readSection] at h
      subst f
      simp [Frame.wire, previous, Lines.wire]
    | cons b bs =>
      cases he : pushLine? (b :: bs) rev with
      | none => simp [readSection, he] at h
      | some rev' =>
        simp [readSection, he] at h
        rw [ih rev' h, pushLine_wire he]
        simp [Lines.wire, List.append_assoc]

theorem scan_wire {s : Octets} {f : Frame} (h : scan s = some f) : f.wire = s := by
  have eq := section_wire (splitLines s).finalLine (splitLines s).complete [] h
  change f.wire = [] ++ (splitAux [] s).wire at eq
  simpa [splitAux_wire] using eq

theorem frame_iff {e : Encoding} {p : Profile} {s : Octets} {f : Frame} :
    frame? e p s = some f ↔ f.wire = s ∧ framed e p f := by
  cases hs : scan s with
  | none =>
    simp [frame?, hs]
    rintro rfl ⟨h, _⟩
    simp_all
  | some found =>
    have eq := scan_wire hs
    cases p <;> simp [frame?, hs, framed, Option.bind_eq_some_iff] <;> grind

end Silmaril.Proofs.Formats.Email.IMF.Wire
