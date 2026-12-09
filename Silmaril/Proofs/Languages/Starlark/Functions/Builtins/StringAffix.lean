module

public import Silmaril.Languages.Starlark.Functions.Builtins.StringAffix.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists

theorem affixTests_iff_affixTest (kind : StringAffix) (window candidate : List UInt8) (flag : Bool) :
    AffixTests kind window candidate flag ↔ affixTest kind window candidate = flag := by
  have tested : AffixTests kind window candidate (affixTest kind window candidate) := by
    cases kind
    · exact List.isPrefixOf_iff_prefix (l₁ := candidate) (l₂ := window)
    · exact List.isSuffixOf_iff_suffix (l₁ := candidate) (l₂ := window)
  constructor
  · intro rel
    unfold AffixTests at tested rel
    exact Bool.eq_iff_iff.mpr (tested.trans rel.symm)
  · intro eq
    exact eq ▸ tested

private theorem alternatives_eq {kind : StringAffix} {window : List UInt8} {position : Nat}
    {fields : List Value} {out : Except Error Bool} (ran : AffixAlternatives kind window position fields out) :
    affixAlternatives kind window position fields = out := by
  induction ran with
  | empty => rfl
  | matched tested => simp only [affixAlternatives, (affixTests_iff_affixTest ..).mp tested, ite_true]
  | skipped tested _ ih =>
    simp only [affixAlternatives, (affixTests_iff_affixTest ..).mp tested, Bool.false_eq_true, ite_false, ih]
  | @invalid position candidate rest notString =>
    cases candidate <;> first | exact (notString _ rfl).elim | rfl

private theorem alternatives_run (kind : StringAffix) (window : List UInt8) (position : Nat) (fields : List Value) :
    AffixAlternatives kind window position fields (affixAlternatives kind window position fields) := by
  induction fields generalizing position with
  | nil => exact .empty _
  | cons candidate rest ih =>
    cases candidate
    case string text =>
      cases checked : affixTest kind window text.toUTF8.toList with
      | true => simpa only [affixAlternatives, checked, ite_true] using
          (AffixAlternatives.matched (position := position) (rest := rest) ((affixTests_iff_affixTest ..).mpr checked))
      | false => simpa only [affixAlternatives, checked, Bool.false_eq_true, ite_false] using
          (AffixAlternatives.skipped ((affixTests_iff_affixTest ..).mpr checked) (ih (position + 1)))
    all_goals exact .invalid (by intro _ eq; cases eq)

private theorem patterns_eq {heap : Heap} {kind : StringAffix} {window : List UInt8}
    {value : Value} {out : Except Error Bool} (ran : AffixPatterns heap kind window value out) :
    affixPattern heap kind window value = out := by
  cases ran with
  | single tested => simp only [affixPattern, (affixTests_iff_affixTest ..).mp tested]
  | tupleError read => simp [affixPattern, bind, Except.bind, read]
  | tuple read ran => simp [affixPattern, bind, Except.bind, read, alternatives_eq ran]
  | @invalid value notString notTuple =>
    cases value <;> first | exact (notString _ rfl).elim | exact (notTuple _ rfl).elim | rfl

private theorem patterns_run (heap : Heap) (kind : StringAffix) (window : List UInt8) (value : Value) :
    AffixPatterns heap kind window value (affixPattern heap kind window value) := by
  cases value
  case string => exact .single ((affixTests_iff_affixTest ..).mpr rfl)
  case tuple address =>
    simp only [affixPattern, bind, Except.bind]
    cases read : heap.tupleFields address with
    | error => exact .tupleError read
    | ok fields => exact .tuple read (alternatives_run kind window 0 fields)
  all_goals exact .invalid (by intro _ eq; cases eq) (by intro _ eq; cases eq)

private theorem bound_eq {start : Bool} {length : Nat} {value : Option Value} {out : Except Error Nat}
    (ran : StringAffixBounds start length value out) : stringAffixBound start length value = out :=
  (windowBounds_iff_checkedWindowBound ..).mp ran

private theorem bound_run (start : Bool) (length : Nat) (value : Option Value) :
    StringAffixBounds start length value (stringAffixBound start length value) :=
  (windowBounds_iff_checkedWindowBound ..).mpr rfl

private theorem query_eq {heap : Heap} {kind : StringAffix} {receiver : String}
    {pattern : Value} {start stop : Option Value} {out : Except Error Bool}
    (ran : StringAffixQueries heap kind receiver pattern start stop out) :
    stringAffixQuery heap kind receiver pattern start stop = out := by
  cases ran with
  | startError start => simp only [stringAffixQuery, bind, Except.bind, bound_eq start]
  | endError start stop => simp only [stringAffixQuery, bind, Except.bind, bound_eq start, bound_eq stop]
  | checked start stop tested =>
    simp only [stringAffixQuery, bind, Except.bind, bound_eq start, bound_eq stop, patterns_eq tested]

private theorem query_run (heap : Heap) (kind : StringAffix) (receiver : String)
    (pattern : Value) (start stop : Option Value) :
    StringAffixQueries heap kind receiver pattern start stop (stringAffixQuery heap kind receiver pattern start stop) := by
  have exactQuery (out : Except Error Bool) (ran : StringAffixQueries heap kind receiver pattern start stop out) :=
    query_eq ran ▸ ran
  have first := bound_run true receiver.toUTF8.size start
  cases startAt : stringAffixBound true receiver.toUTF8.size start with
  | error => exact exactQuery _ (.startError (startAt ▸ first))
  | ok firstIndex =>
    have last := bound_run false receiver.toUTF8.size stop
    cases stopAt : stringAffixBound false receiver.toUTF8.size stop with
    | error => exact exactQuery _ (.endError (startAt ▸ first) (stopAt ▸ last))
    | ok lastIndex =>
      exact exactQuery _ (.checked (startAt ▸ first) (stopAt ▸ last)
        (patterns_run heap kind (receiver.toUTF8.extract firstIndex lastIndex).toList pattern))

theorem stringAffixes_iff_stringAffixAt (state : State) (kind : StringAffix) (receiver : String)
    (pattern : Value) (start stop : Option Value) (out : Outcome Value) :
    StringAffixes state kind receiver pattern start stop out ↔ stringAffixAt kind receiver pattern start stop state = out := by
  constructor
  · intro ran
    cases ran with
    | checked ran => rw [stringAffixAt, query_eq ran]
  · intro eq
    rw [← eq]
    exact .checked (query_run state.heap kind receiver pattern start stop)

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
