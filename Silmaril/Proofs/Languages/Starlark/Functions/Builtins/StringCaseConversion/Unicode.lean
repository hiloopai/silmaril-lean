module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringCaseConversion.Operational.Defs
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter.Unicode
import Init.Data.Char.Lemmas
import Init.Omega

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins

private theorem mappingRanges_wellFormed : unicodeSimpleCaseRanges.WellFormed 0 0x110000 := by decide

private theorem mappingRanges_targets : ValidCaseTargets unicodeSimpleCaseRanges := by decide

private theorem valid_shift_at {first last code : Nat} {delta : Int}
    (valid : ValidCaseShift first last delta) (lower : first ≤ code) (upper : code ≤ last) :
    0 ≤ (code : Int) + delta ∧ ((code : Int) + delta).toNat.isValidChar := by
  unfold ValidCaseShift at valid
  rcases valid with ⟨firstBound, lastBound⟩ | ⟨firstBound, lastBound⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · exact ⟨by omega, .inr ⟨by omega, by omega⟩⟩

private theorem label_target_valid {ranges : ScalarIntervalTree SimpleCaseDeltas} {code : Nat}
    {deltas : SimpleCaseDeltas} (valid : ValidCaseTargets ranges) (label : ranges.HasLabel code deltas)
    (mapping : SimpleCaseMapping) :
    0 ≤ (code : Int) + deltas.forMapping mapping ∧ ((code : Int) + deltas.forMapping mapping).toNat.isValidChar := by
  induction ranges with
  | empty => exact label.elim
  | interval first last found left right leftIH rightIH =>
    rcases valid with ⟨lower, upper, title, leftValid, rightValid⟩
    rcases label with ⟨firstBound, lastBound, equal⟩ | inLeft | inRight
    · subst found
      cases mapping with
      | lower => exact valid_shift_at lower firstBound lastBound
      | upper => exact valid_shift_at upper firstBound lastBound
      | title => exact valid_shift_at title firstBound lastBound
    · exact leftIH leftValid inLeft
    · exact rightIH rightValid inRight

private theorem applyCaseDelta_target (mapping : SimpleCaseMapping) (c : Char) (deltas : SimpleCaseDeltas)
    (label : unicodeSimpleCaseRanges.HasLabel c.toNat deltas) :
    ((applyCaseDelta mapping c deltas).toNat : Int) = (c.toNat : Int) + deltas.forMapping mapping := by
  obtain ⟨nonnegative, valid⟩ := label_target_valid mappingRanges_targets label mapping
  rw [applyCaseDelta, Char.ofNat, dite_eq_left valid]
  exact Int.toNat_of_nonneg nonnegative

theorem mapsSimpleCase_iff_mapSimpleCase (mapping : SimpleCaseMapping) (c emitted : Char) :
    MapsSimpleCase mapping c emitted ↔ mapSimpleCase mapping c = emitted := by
  constructor
  · intro ran
    cases ran with
    | identity absent =>
      unfold mapSimpleCase
      cases reached : unicodeSimpleCaseRanges.lookup c.toNat with
      | none => rfl
      | some deltas =>
        exact (absent deltas ((lookup_eq_some_iff_hasLabel mappingRanges_wellFormed ..).mp reached)).elim
    | @shifted deltas emitted label target =>
      have reached := (lookup_eq_some_iff_hasLabel mappingRanges_wellFormed ..).mpr label
      rw [mapSimpleCase, reached]
      change applyCaseDelta mapping c deltas = emitted
      apply Char.toNat_inj.mp
      have mapped := applyCaseDelta_target mapping c _ label
      omega
  · intro eq
    subst emitted
    unfold mapSimpleCase
    cases reached : unicodeSimpleCaseRanges.lookup c.toNat with
    | none =>
      refine .identity fun deltas label => ?_
      have present := (lookup_eq_some_iff_hasLabel mappingRanges_wellFormed c.toNat deltas).mpr label
      simp [reached] at present
    | some deltas =>
      have label := (lookup_eq_some_iff_hasLabel mappingRanges_wellFormed ..).mp reached
      exact .shifted label (applyCaseDelta_target mapping c deltas label)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
