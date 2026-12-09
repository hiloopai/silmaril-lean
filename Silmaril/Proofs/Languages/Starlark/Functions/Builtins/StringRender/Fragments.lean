module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Fragments.Operational.Defs
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Aggregate.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.StringRender.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

theorem rendersFragment_iff (heap : Heap) (quoted : Bool) (value : Value)
    (out : Except Error FormatFragment) :
    RendersFragment heap quoted value out ↔ renderFragment heap quoted value = out := by
  constructor
  · intro ran
    cases ran with
    | base h base => simp [renderFragment, h, (rendersFormat_iff ..).mp base]
    | plan h scanned | fault h scanned =>
      simp [renderFragment, h, (aggregateRuns_iff ..).mp scanned, Except.mapError, Except.map]
  · intro eq
    cases h : usesRenderPlan value with
    | false =>
      have ran := RendersFragment.base (heap := heap) h ((rendersFormat_iff quoted value _).mpr rfl)
      exact (show (renderFormat quoted value).map FormatFragment.piece = out from by
        simpa [renderFragment, h] using eq) ▸ ran
    | true =>
      cases observed : scanAggregate heap .repr aggregateRenderWork [.visit aggregateRenderDepth [] value] [] with
      | ok pieces =>
        have ran := RendersFragment.plan (quoted := quoted) h ((aggregateRuns_iff ..).mpr observed)
        exact (show .ok (.aggregate pieces) = out from by
          simpa [renderFragment, h, observed, Except.mapError, Except.map] using eq) ▸ ran
      | error error =>
        have ran := RendersFragment.fault (quoted := quoted) h ((aggregateRuns_iff ..).mpr observed)
        exact (show .error (aggregateFieldError quoted error) = out from by
          simpa [renderFragment, h, observed, Except.mapError, Except.map] using eq) ▸ ran

private theorem fragment_size (fragment : FormatFragment) : fragment.size = fragment.contents.length := by
  cases fragment with
  | piece one => exact formatPiece_size_eq_length one
  | aggregate pieces =>
    simp only [FormatFragment.size, FormatFragment.contents, List.length_flatMap, ← formatPiece_size_eq_length]

private theorem byteCount (fragments : List FormatFragment) :
    (fragments.map FormatFragment.size).sum = (fragments.flatMap FormatFragment.contents).length := by
  simp only [List.length_flatMap, ← fragment_size]

theorem packsFragments_iff (fragments : List FormatFragment) (out : Except Error Value) :
    PacksFragments fragments out ↔ packFragments fragments = out := by
  have fits (work : (fragments.map FormatFragment.quoteCharge).sum ≤ aggregateRenderWork)
      (size : (fragments.flatMap FormatFragment.contents).length ≤ sequenceSizeLimit) :
      packFragments fragments = .ok (Value.ofStringBytes (fragments.flatMap FormatFragment.contents).toArray) := by
    unfold packFragments
    rw [ite_eq_right (Nat.not_lt.mpr work), byteCount]
    simp only [checkSequenceSize, ite_eq_left size, bind, Except.bind, pure, Except.pure]
  have large (work : (fragments.map FormatFragment.quoteCharge).sum ≤ aggregateRenderWork)
      (size : sequenceSizeLimit < (fragments.flatMap FormatFragment.contents).length) :
      packFragments fragments = .error (.sequenceSizeLimit (fragments.flatMap FormatFragment.contents).length) := by
    unfold packFragments
    rw [ite_eq_right (Nat.not_lt.mpr work), byteCount]
    simp only [checkSequenceSize, ite_eq_right (Nat.not_le.mpr size), bind, Except.bind]
  have exhausted (work : aggregateRenderWork < (fragments.map FormatFragment.quoteCharge).sum) :
      packFragments fragments = .error .renderWorkLimit := by simp only [packFragments, ite_eq_left work]
  constructor
  · intro ran
    cases ran with
    | fit work size => exact fits work size
    | oversized work size => exact large work size
    | work work => exact exhausted work
  · intro eq
    by_cases work : (fragments.map FormatFragment.quoteCharge).sum ≤ aggregateRenderWork
    · by_cases size : (fragments.flatMap FormatFragment.contents).length ≤ sequenceSizeLimit
      · exact ((fits work size).symm.trans eq) ▸ PacksFragments.fit work size
      · exact ((large work (Nat.lt_of_not_ge size)).symm.trans eq) ▸ PacksFragments.oversized work (Nat.lt_of_not_ge size)
    · exact ((exhausted (Nat.lt_of_not_ge work)).symm.trans eq) ▸ PacksFragments.work (Nat.lt_of_not_ge work)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
