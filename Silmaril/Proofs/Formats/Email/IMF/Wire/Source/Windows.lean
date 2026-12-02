module

public import Silmaril.Formats.Email.IMF.Wire.Source.Defs

import Silmaril.Formats.Email.IMF.Wire.Thms

public section

namespace Silmaril.Proofs.Formats.Email.IMF.Wire.Source

open Silmaril.Formats.Email.IMF
open FieldValues Message Wire Wire.Source

variable {enc : Encoding} {p : Profile} {src : ByteArray} {f : Frame}

/-- A physical decomposition locates its middle piece uniquely, including when empty. -/
theorem slice_middle {pre value post : Octets}
    (h : src.data.toList = pre ++ value ++ post) :
    slice? src ⟨pre.length, value.length⟩ = some value.toByteArray := by
  have length := congrArg List.length h
  simp only [List.length_append, Array.length_toList] at length
  have bound : pre.length + value.length ≤ src.size := by change _ ≤ src.data.size; omega
  simp only [slice?, Silmaril.Span.Absolute.Fits, Silmaril.Span.Absolute.stop, bound,
    ite_true, Option.some.injEq]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp [h, List.append_assoc]

private theorem raw (h : Wire.Source.frame? enc p src = some f) : src.data.toList = f.wire :=
  (Wire.frame_iff.mp h).1.symm

theorem header_slice (h : Wire.Source.frame? enc p src = some f) :
    slice? src (headerSpan f) = some (f.fields.flatMap RawField.wire).toByteArray :=
  slice_middle (pre := []) (raw h)

theorem body_slice {body : Octets} (h : Wire.Source.frame? enc p src = some f)
    (hb : f.body = some body) :
    (bodySpan? f).bind (slice? src) = some body.toByteArray := by
  let pre := f.fields.flatMap RawField.wire ++ [13, 10]
  have split : src.data.toList = pre ++ body ++ [] := by
    simpa [Frame.wire, hb, pre, List.append_assoc] using raw h
  simpa [pre, bodySpan?, headerSpan, hb, Silmaril.Span.Absolute.stop] using slice_middle split

theorem field_slice {i : Nat} {field : RawField} (h : Wire.Source.frame? enc p src = some f)
    (hi : f.fields[i]? = some field) :
    (fieldBodySpan? f i).bind (slice? src) = some field.body.toByteArray := by
  obtain ⟨bound, elt⟩ := List.getElem?_eq_some_iff.mp hi
  let earlier := f.fields.take i
  let suffix := f.fields.drop (i + 1)
  have layout : f.fields = earlier ++ field :: suffix := by
    rw [← elt, ← List.drop_eq_getElem_cons bound, List.take_append_drop]
  let pre := earlier.flatMap RawField.wire ++ field.name ++ field.beforeColon ++ [58]
  let post := [13, 10] ++ suffix.flatMap RawField.wire ++ f.body.elim [] (fun b => [13, 10] ++ b)
  have split : src.data.toList = pre ++ field.body ++ post := by
    rw [raw h, Frame.wire, layout]
    simp [pre, post, RawField.wire, List.flatMap_append, List.append_assoc]
  simpa [fieldBodySpan?, hi, pre, earlier, RawField.bodyStart] using slice_middle split

theorem simple_sound {span : Silmaril.Span.Absolute} {a : SimpleAddress}
    (h : readSimpleAt? src span = some a) :
    ∃ bytes, slice? src span = some bytes ∧ a.generate? = some bytes.data.toList ∧
      Wire.address .ascii .modern bytes.data.toList (.mailboxList bytes.data.toList []) := by
  obtain ⟨bytes, hs, ha⟩ := Option.bind_eq_some_iff.mp h
  have gen : a.generate? = some bytes.data.toList := by
    simpa using (Option.filter_eq_some_iff.mp ha).2
  exact ⟨bytes, hs, gen, Wire.generate_address gen⟩

/-- A larger containing file cannot alter the language on the designated window. -/
theorem reads_middle {α : Type} {R : Octets → α → Prop} {pre s post : Octets} {v : α}
    (hs : src.data.toList = pre ++ s ++ post) :
    ReadsAt R src ⟨pre.length, s.length⟩ v ↔ R s v := by
  simp [ReadsAt, slice_middle hs]

theorem strict_windows (enc : Encoding) (pre post : Octets) :
    ∃ s : Octets, let src := (pre ++ s ++ post).toByteArray
      let span : Silmaril.Span.Absolute := ⟨pre.length, s.length⟩
      (∃ a, ReadsAt (Wire.address enc .receive) src span a) ∧
        ¬ ∃ a, ReadsAt (Wire.address enc .modern) src span a := by
  obtain ⟨_, s, yes, no⟩ := Set.ssubset_iff_exists.mp (Wire.address_language_strict enc)
  refine ⟨s, ?_⟩
  have hs : (pre ++ s ++ post).toByteArray.data.toList = pre ++ s ++ post := by simp
  simp only [reads_middle hs]
  exact ⟨yes, no⟩

end Silmaril.Proofs.Formats.Email.IMF.Wire.Source
