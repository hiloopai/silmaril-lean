module

public import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins

private theorem separate_sound {seen keywords out} (ran : FailSeparates seen keywords out) :
    failSeparator seen keywords = out := by
  induction ran with
  | default | done => rfl
  | unknown different => simp [failSeparator, different]
  | repeated => rfl
  | wrongType bytes => simp [failSeparator, bytes]
  | bound bytes _ ih => simp [failSeparator, bytes, ih]

private theorem separate_runs (keywords : List (String × Value)) (seen : Option (Array UInt8)) :
    FailSeparates seen keywords (failSeparator seen keywords) := by
  induction keywords generalizing seen with
  | nil => cases seen with | none => exact .default | some bytes => exact .done bytes
  | cons value rest ih =>
    obtain ⟨name, value⟩ := value
    by_cases isSep : name = "sep"
    · subst name
      cases seen with
      | some => exact .repeated
      | none =>
        cases bytes : value.stringBytes? with
        | none => exact (by simpa [failSeparator, bytes] using FailSeparates.wrongType (rest := rest) bytes)
        | some bytes' => simpa [failSeparator, bytes] using FailSeparates.bound bytes (ih (some bytes'))
    · simpa [failSeparator, isSep] using FailSeparates.unknown (seen := seen) (value := value) (rest := rest) isSep

theorem failSeparates_iff (seen : Option (Array UInt8)) (keywords : List (String × Value))
    (out : Except Error (Array UInt8)) : FailSeparates seen keywords out ↔ failSeparator seen keywords = out :=
  ⟨separate_sound, fun h => h ▸ separate_runs keywords seen⟩

private theorem piece_sound {heap value out} (ran : FailPieces heap value out) : failPiece heap value = out := by
  cases ran with
  | fault ran => simp [failPiece, (heapStringRenders_iff ..).mp ran, bind, Except.bind]
  | bytes ran bytes => simp [failPiece, (heapStringRenders_iff ..).mp ran, bytes, bind, Except.bind, pure, Except.pure]
  | nontext ran bytes => simp [failPiece, (heapStringRenders_iff ..).mp ran, bytes, bind, Except.bind]

private theorem piece_runs (heap : Heap) (value : Value) : FailPieces heap value (failPiece heap value) := by
  cases rendered : stringRenderIn heap .str value with
  | error error =>
    simpa [failPiece, rendered, bind, Except.bind] using FailPieces.fault ((heapStringRenders_iff ..).mpr rendered)
  | ok text =>
    cases bytes : text.stringBytes? with
    | none => simpa [failPiece, rendered, bytes, bind, Except.bind] using
        FailPieces.nontext ((heapStringRenders_iff ..).mpr rendered) bytes
    | some piece => simpa [failPiece, rendered, bytes, bind, Except.bind, pure, Except.pure] using
        FailPieces.bytes ((heapStringRenders_iff ..).mpr rendered) bytes

private theorem write_sound {heap sep written first values out} (ran : FailWrites heap sep written first values out) :
    failWrite heap sep written first values = out := by
  induction ran with
  | done => rfl
  | fault ran => simp [failWrite, piece_sound ran, bind, Except.bind]
  | oversized ran size =>
    simp only [Array.size_append] at size ⊢
    simp [failWrite, piece_sound ran, checkSequenceSize, Nat.not_le.mpr size, bind, Except.bind]
  | next ran size _ ih =>
    simp only [Array.size_append] at size
    simp [failWrite, piece_sound ran, checkSequenceSize, size, bind, Except.bind, ih]

private theorem write_runs (heap : Heap) (sep : Array UInt8) (values : List Value) (written : Array UInt8) (first : Bool) :
    FailWrites heap sep written first values (failWrite heap sep written first values) := by
  induction values generalizing written first with
  | nil => exact .done
  | cons value values ih =>
    have reads := piece_runs heap value
    cases ran : failPiece heap value with
    | error error =>
      rw [ran] at reads
      simpa [failWrite, ran, bind, Except.bind] using
        FailWrites.fault (sep := sep) (written := written) (first := first) (rest := values) reads
    | ok piece =>
      rw [ran] at reads
      let next := written ++ ((if first then #[] else sep) ++ piece)
      by_cases fits : next.size ≤ sequenceSizeLimit
      · have size : written.size + ((if first then #[] else sep).size + piece.size) ≤ sequenceSizeLimit :=
          by simpa [next] using fits
        simpa [failWrite, ran, checkSequenceSize, size, bind, Except.bind, next] using
          FailWrites.next reads fits (ih next false)
      · have above : sequenceSizeLimit < next.size := Nat.lt_of_not_ge fits
        have size : ¬ written.size + ((if first then #[] else sep).size + piece.size) ≤ sequenceSizeLimit :=
          by simpa [next] using fits
        simpa [failWrite, ran, checkSequenceSize, size, bind, Except.bind, next] using
          FailWrites.oversized (rest := values) reads above

theorem failWrites_iff (heap : Heap) (sep : Array UInt8) (written : Array UInt8) (first : Bool) (values : List Value)
    (out : Except Error (Array UInt8)) : FailWrites heap sep written first values out ↔
    failWrite heap sep written first values = out :=
  ⟨write_sound, fun h => h ▸ write_runs heap sep values written first⟩

theorem failCalls_iff (actual : Actual) (state : State) (out : Outcome Value) :
    FailCalls actual state out ↔ failCall actual state = out := by
  constructor
  · intro ran
    cases ran with
    | keyword keys => simp [failCall, separate_sound keys, bind, Except.bind]
    | render keys writes | message keys writes => simp [failCall, separate_sound keys, write_sound writes, bind, Except.bind]
  · intro eq
    subst out
    cases keys : failSeparator none actual.keywords with
    | error e =>
      simpa [failCall, keys, bind, Except.bind] using
        FailCalls.keyword (actual := actual) (state := state) ((failSeparates_iff ..).mpr keys)
    | ok sep =>
      have checked := (failSeparates_iff ..).mpr keys
      cases writes : failWrite state.heap sep failPrefix true actual.positional with
      | error error => simpa [failCall, keys, writes, bind, Except.bind] using
          FailCalls.render checked ((failWrites_iff ..).mpr writes)
      | ok bytes => simpa [failCall, keys, writes, bind, Except.bind] using
          FailCalls.message checked ((failWrites_iff ..).mpr writes)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
