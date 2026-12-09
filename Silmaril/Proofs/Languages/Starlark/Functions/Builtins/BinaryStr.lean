module

public import Silmaril.Languages.Starlark.Functions.Builtins.BinaryStr.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration (RuneCursor RuneSteps runeSteps_iff)
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem decoded_cons (c : Char) (chars : List Char) :
    (String.ofList (c :: chars)).utf8ByteSize = c.utf8Size + (String.ofList chars).utf8ByteSize := by
  rw [show c :: chars = [c] ++ chars from rfl, String.ofList_append, String.utf8ByteSize_append]
  exact congrArg (· + (String.ofList chars).utf8ByteSize) String.utf8ByteSize_singleton

private theorem decodes_total (cursor : RuneCursor) : ∃ chars, BinaryStr.Decodes cursor chars := by
  cases step : cursor.advance with
  | none => exact ⟨[], .eof ((runeSteps_iff ..).mpr step)⟩
  | some pair =>
    obtain ⟨c, rest⟩ := pair
    obtain ⟨chars, ran⟩ := decodes_total rest
    exact ⟨c :: chars, .next ((runeSteps_iff ..).mpr step) ran⟩
termination_by cursor.bytesLeft
decreasing_by exact cursor.advance_decreases step

private theorem measure_eq {cursor : RuneCursor} {chars : List Char}
    (ran : BinaryStr.Decodes cursor chars) (size : Nat) :
    BinaryStr.measure cursor size = size + (String.ofList chars).utf8ByteSize := by
  induction ran generalizing size with
  | eof read => rw [BinaryStr.measure, (runeSteps_iff ..).mp read]; rfl
  | next read _ ih =>
    rw [BinaryStr.measure, (runeSteps_iff ..).mp read]
    dsimp only
    rw [ih, decoded_cons, Nat.add_assoc]

private theorem scan_eq {cursor : RuneCursor} {chars : List Char}
    (ran : BinaryStr.Decodes cursor chars) (size : Nat) (reversed : List Char)
    (fits : size ≤ sequenceSizeLimit) :
    BinaryStr.scan cursor size reversed =
      if size + (String.ofList chars).utf8ByteSize ≤ sequenceSizeLimit then
        .ok (.string (String.ofList (reversed.reverse ++ chars)))
      else .error (.sequenceSizeLimit (size + (String.ofList chars).utf8ByteSize)) := by
  induction ran generalizing size reversed with
  | eof read =>
    rw [BinaryStr.scan, (runeSteps_iff ..).mp read]
    simp only [show (String.ofList []).utf8ByteSize = 0 from rfl, Nat.add_zero, List.append_nil, ite_eq_left fits]
  | @next cursor rest c chars read ran ih =>
    rw [BinaryStr.scan, (runeSteps_iff ..).mp read, decoded_cons, ← Nat.add_assoc]
    dsimp only
    by_cases limb : size + c.utf8Size ≤ sequenceSizeLimit
    · rw [ite_eq_left limb, ih _ _ limb]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · rw [ite_eq_right limb, measure_eq ran]
      rw [ite_eq_right (by omega)]

theorem converts_iff (payload : Array UInt8) (out : Except Error Value) :
    BinaryStr.Converts payload out ↔ BinaryStr.convert payload = out := by
  have sound : ∀ {out}, BinaryStr.Converts payload out → BinaryStr.convert payload = out := by
    intro out ran
    cases ran with
    | text read fits => simp [BinaryStr.convert, scan_eq read 0 [] (Nat.zero_le _), fits]
    | oversized read large => simp [BinaryStr.convert, scan_eq read 0 [] (Nat.zero_le _), Nat.not_le.mpr large]
  refine ⟨sound, ?_⟩
  intro computed
  obtain ⟨chars, read⟩ := decodes_total ⟨⟨payload⟩, 0⟩
  by_cases fits : (String.ofList chars).utf8ByteSize ≤ sequenceSizeLimit
  · have ran := BinaryStr.Converts.text read fits
    exact ((sound ran).symm.trans computed) ▸ ran
  · have ran := BinaryStr.Converts.oversized read (Nat.lt_of_not_ge fits)
    exact ((sound ran).symm.trans computed) ▸ ran

theorem callStringRenders_iff (heap : Heap) (kind : StringRender) (value : Value) (out : Except Error Value) :
    CallStringRenders heap kind value out ↔ stringRenderCallIn heap kind value = out := by
  have other (apart : ∀ payload, value ≠ .bytes payload) (notView : ∀ payload, value ≠ .bytesElems payload) :
      stringRenderCallIn heap kind value = stringRenderIn heap kind value := by
    cases kind <;> cases value <;> first | rfl | exact (apart _ rfl).elim | exact (notView _ rfl).elim
  constructor
  · intro ran
    cases ran with
    | binary ran => exact (converts_iff ..).mp ran
    | binaryRepr ran => exact (BinaryRepr.renders_iff ..).mp ran
    | bytesElems ran => cases kind <;> exact (BytesElems.displays_iff ..).mp ran
    | other apart notView ran => exact (other apart notView).trans ((heapStringRenders_iff ..).mp ran)
  · intro computed
    by_cases pair : ∃ payload, value = .bytes payload
    · obtain ⟨payload, rfl⟩ := pair
      cases kind with
      | str => exact .binary ((converts_iff ..).mpr computed)
      | repr => exact .binaryRepr ((BinaryRepr.renders_iff ..).mpr computed)
    · have apart : ∀ payload, value ≠ .bytes payload := fun p v => pair ⟨p, v⟩
      by_cases view : ∃ payload, value = .bytesElems payload
      · obtain ⟨payload, rfl⟩ := view
        cases kind <;> exact .bytesElems ((BytesElems.displays_iff ..).mpr computed)
      · have notView : ∀ payload, value ≠ .bytesElems payload := fun p v => view ⟨p, v⟩
        exact .other apart notView ((heapStringRenders_iff ..).mpr ((other apart notView).symm.trans computed))

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
