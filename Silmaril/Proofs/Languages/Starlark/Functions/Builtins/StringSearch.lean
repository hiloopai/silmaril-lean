module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringSearch.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Thms
import Init.Data.List.Nat.Range
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch.Count

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

private theorem byteSearch_run (reverse : Bool) (window needle : ByteArray) :
    ByteSearches reverse window needle (byteSearch reverse window needle) := by
  let count := window.size + 1 - needle.size
  let offset := fun step => if reverse then count - 1 - step else step
  let candidate := fun (step : Nat) => byteMatchesAt window needle (offset step)
  change ByteSearches reverse window needle (((List.range count).find? candidate).map offset)
  have fits (i : Nat) : i < count ↔ i + needle.size ≤ window.size := by dsimp [count]; omega
  have valid (step : Nat) (h : step < count) : offset step < count := by
    cases reverse <;> simp [offset] <;> omega
  have inverse (step : Nat) (h : step < count) : offset (offset step) = step := by
    cases reverse <;> simp [offset] <;> omega
  have precedes (step other : Nat) (h : step < count) (ho : other < count) :
      (if reverse then offset step < offset other else offset other < offset step) ↔ other < step := by
    cases reverse <;> simp [offset] <;> omega
  have accepts (step : Nat) (h : step < count) :
      candidate step = true ↔ ByteOccurrence window needle (offset step) :=
    byteMatchesAt_iff ((fits _).mp (valid _ h))
  cases found : (List.range count).find? candidate with
  | none =>
    apply ByteSearches.miss
    intro i occurrence
    have hi := (fits i).mpr occurrence.1
    have rejected := List.find?_range_eq_none.mp found (offset i) (valid i hi)
    have accepted := (accepts (offset i) (valid i hi)).mpr (by simpa only [inverse i hi] using occurrence)
    simp [accepted] at rejected
  | some step =>
    obtain ⟨accepted, inRange, earlier⟩ := List.find?_range_eq_some.mp found
    have h := List.mem_range.mp inRange
    apply ByteSearches.hit ((accepts step h).mp accepted)
    intro i earlierOffset occurrence
    have hi := (fits i).mpr occurrence.1
    have before : offset i < step := (precedes step (offset i) h (valid i hi)).mp
      (by simpa only [inverse i hi] using earlierOffset)
    have rejected := earlier (offset i) before
    have accepted := (accepts (offset i) (valid i hi)).mpr (by simpa only [inverse i hi] using occurrence)
    simp [accepted] at rejected

private theorem searches_unique {reverse : Bool} {window needle : ByteArray} {left right : Option Nat}
    (computed : ByteSearches reverse window needle left) (ran : ByteSearches reverse window needle right) :
    left = right := by
  cases ran with
  | @hit j occurs earlier =>
    cases computed with
    | @hit i computedOccurs computedEarlier =>
      rcases Nat.lt_trichotomy i j with lt | rfl | gt
      · cases reverse
        · exact (earlier i lt computedOccurs).elim
        · exact (computedEarlier j lt occurs).elim
      · rfl
      · cases reverse
        · exact (computedEarlier j gt occurs).elim
        · exact (earlier i gt computedOccurs).elim
    | miss absent => exact (absent j occurs).elim
  | miss absent =>
    cases computed with
    | @hit i occurs _ => exact (absent i occurs).elim
    | miss => rfl

private theorem byteSearch_eq {reverse : Bool} {window needle : ByteArray} {out : Option Nat}
    (ran : ByteSearches reverse window needle out) : byteSearch reverse window needle = out :=
  searches_unique (byteSearch_run reverse window needle) ran

theorem byteSearches_iff_byteSearch (reverse : Bool) (window needle : ByteArray) (out : Option Nat) :
    ByteSearches reverse window needle out ↔ byteSearch reverse window needle = out :=
  ⟨byteSearch_eq, fun eq => eq ▸ byteSearch_run reverse window needle⟩

private theorem bound_eq {kind : StringSearch} {start : Bool} {length : Nat}
    {value : Option Value} {out : Except Error Nat} (ran : StringSearchBounds kind start length value out) :
    stringSearchBound kind start length value = out :=
  (windowBounds_iff_checkedWindowBound ..).mp ran

private theorem query_eq {kind : StringSearch} {receiver : String} {needle : Value}
    {start stop : Option Value} {out : Except Error Int}
    (ran : StringSearchQueries kind receiver needle start stop out) :
    stringSearchQuery kind receiver needle start stop = out := by
  cases ran with
  | @needleError needle _ _ invalid =>
    cases needle <;> first | exact (invalid _ rfl).elim | rfl
  | startError start => simp only [stringSearchQuery, bind, Except.bind, bound_eq start]
  | endError start stop =>
    simp only [stringSearchQuery, bind, Except.bind, bound_eq start, bound_eq stop]
  | hit search start stop found =>
    simp only [stringSearchQuery, bind, Except.bind, bound_eq start, bound_eq stop, ite_eq_right search, byteSearch_eq found]
    rfl
  | miss search start stop found policy =>
    simp only [stringSearchQuery, bind, Except.bind, bound_eq start, bound_eq stop, ite_eq_right search, byteSearch_eq found,
      policy, Bool.false_eq_true, ite_false]
    rfl
  | absent search start stop found policy =>
    simp only [stringSearchQuery, bind, Except.bind, bound_eq start, bound_eq stop, ite_eq_right search, byteSearch_eq found,
      policy, ite_true]
    rfl

  | counted count start stop ran =>
    subst kind
    simp only [stringSearchQuery, bind, Except.bind, bound_eq start, bound_eq stop, ite_true,
      (byteCounts_iff_byteCount ..).mp ran]
    rfl

private theorem query_run (kind : StringSearch) (receiver : String) (needle : Value)
    (start stop : Option Value) :
    StringSearchQueries kind receiver needle start stop (stringSearchQuery kind receiver needle start stop) := by
  have exactQuery (out : Except Error Int) (ran : StringSearchQueries kind receiver needle start stop out) :=
    query_eq ran ▸ ran
  cases needle with
  | string needle =>
    have first := (windowBounds_iff_checkedWindowBound ..).mpr
      (rfl : stringSearchBound kind true receiver.toUTF8.size start = _)
    cases startAt : stringSearchBound kind true receiver.toUTF8.size start with
    | error => exact exactQuery _ (.startError (startAt ▸ first))
    | ok i =>
      have last := (windowBounds_iff_checkedWindowBound ..).mpr
        (rfl : stringSearchBound kind false receiver.toUTF8.size stop = _)
      cases stopAt : stringSearchBound kind false receiver.toUTF8.size stop with
      | error => exact exactQuery _ (.endError (startAt ▸ first) (stopAt ▸ last))
      | ok j =>
        by_cases countMethod : kind = .count
        · exact exactQuery _ (.counted countMethod (startAt ▸ first) (stopAt ▸ last)
            ((byteCounts_iff_byteCount ..).mpr rfl))
        · have checked := byteSearch_run kind.reverse (receiver.toUTF8.extract i j) needle.toUTF8
          cases searched : byteSearch kind.reverse (receiver.toUTF8.extract i j) needle.toUTF8 with
          | some =>
            exact exactQuery _ (.hit countMethod (startAt ▸ first) (stopAt ▸ last) (searched ▸ checked))
          | none =>
            cases policy : kind.requiresMatch with
            | false =>
              exact exactQuery _ (.miss countMethod (startAt ▸ first) (stopAt ▸ last) (searched ▸ checked) policy)
            | true =>
              exact exactQuery _ (.absent countMethod (startAt ▸ first) (stopAt ▸ last) (searched ▸ checked) policy)
  | _ => exact exactQuery _ (.needleError (by intro _ eq; cases eq))

theorem stringSearches_iff_stringSearchAt (state : State) (kind : StringSearch) (receiver : String)
    (needle : Value) (start stop : Option Value) (out : Outcome Value) :
    StringSearches state kind receiver needle start stop out ↔ stringSearchAt kind receiver needle start stop state = out := by
  constructor
  · rintro ⟨ran⟩
    rw [stringSearchAt, query_eq ran]
  · intro eq
    rw [← eq]
    exact .checked (query_run kind receiver needle start stop)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
