module

import Silmaril.Languages.Starlark.Functions.Builtins.IterableRows.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Zip.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Sorted.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Extremum.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.IntConversion.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.BytesConstruction.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.BytesElems.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Ordinal.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Fail.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Report.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Print.Delivery.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Matches.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Freeze.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.ModuleObject.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.FloatConversion.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.FloatEq.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.Reversed.Thms

import Silmaril.Languages.Starlark.Lists.GoSet.Runtime.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Add.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Discard.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Remove.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Clear.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Pop.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Union.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Intersection.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Difference.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.SymmetricDifference.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Superset.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Subset.Thms
import Silmaril.Languages.Starlark.Lists.GoSet.Update.Thms
public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs
import Silmaril.Languages.Starlark.Lists.Iteration.Thms
import Silmaril.Languages.Starlark.Binary64.Thms
import Silmaril.Languages.Starlark.Lists.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Snapshots
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.DictionaryMutation
import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryConstructor.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ListIndexMutation
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ListSearch
import Silmaril.Languages.Starlark.Functions.Builtins.StringElems.Thms
import Silmaril.Languages.Starlark.Lists.Iteration.Codepoints.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringAffix
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCase
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCaseConversion
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter
import Silmaril.Languages.Starlark.Functions.Builtins.StringFormat.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringJoin
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringPartition
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringRemoveAffix
import Silmaril.Languages.Starlark.Functions.Builtins.BinaryStr.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.BinaryRepr.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringReplace
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSplit
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSplitLines
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringStrip
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringWhitespace

public section

namespace Silmaril.Proofs.Languages.Starlark.Functions.Builtins

open Silmaril.Languages.Starlark.Binary64 (absolute_iff_abs)
open Silmaril.Languages.Starlark.Lists.Iteration (BytesTruth bytesTruth_iff runeCollects_iff runeTests_iff)
open Silmaril.Languages.Starlark.Functions
open Silmaril.Languages.Starlark.Functions.Builtins
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.Iteration
  (Cursor acquireIterator cursorCollects_iff_collect extendList extendsFields_iff_extension finishState
    isIterable iterationSource map_finishState projectCell_finishState truth truth_finishState)

private theorem runBind {α β : Type} (first : Meaning α) (next : α → Meaning β)
    (state : State) : (first >>= next) state = Outcome.resume (first state) next := by
  cases h : first state <;> simp [bind, EStateM.bind, Outcome.resume, h]

private theorem runMap {α β : Type} (f : α → β) (first : Meaning α) (state : State) :
    (f <$> first) state = Outcome.resume (first state) (fun value => pure (f value)) := by
  cases h : first state <;> simp [Functor.map, EStateM.map, Outcome.resume, h] <;> rfl

private theorem items_eq_of_reads {id : Builtin} {state : State}
    {value : Value} {out : Outcome (List Value)} (h : Items id state value out) :
    items id value state = out := by
  cases h with
  | list address =>
    simp only [items, iterationSource, runMap]
    cases listElements address state <;> rfl
  | tuple address =>
    simp only [items, iterationSource, runMap]
    cases tupleElements address state <;> rfl
  | dict address =>
    simp only [items, iterationSource, runMap]
    cases dictEntries address state <;> rfl
  | range yields =>
    exact congrArg (fun values => EStateM.Result.ok values state) ((cursorCollects_iff_collect _ _).mp yields)
  | stringElems yields =>
    exact congrArg (fun values => EStateM.Result.ok values state)
      ((stringElemsCursor_iff ..).mp yields)
  | stringElemOrds bytes =>
    exact congrArg (fun values => EStateM.Result.ok values state)
      (by simpa only [List.drop_zero] using byteOrdinalsSuffix_exact bytes 0)
  | codepoints notLen collected =>
    rw [items, ite_eq_right notLen, (runeCollects_iff ..).mp collected]
    rfl
  | noLength isLen => simp only [items, ite_eq_left isLen]; rfl
  | bytesElems isList rows => subst id; rw [items, ite_eq_left rfl, (BytesElems.collects_iff ..).mp rows]
  | bytesElemsUnsupported notList => simp only [items, ite_eq_right notList]; rfl
  | invalid _ view notElems =>
    cases value <;> first | exact (notElems _ rfl).elim | (simp_all [IsCollection, runeView?] <;> rfl)

private theorem reads_items (id : Builtin) (state : State) (value : Value) :
    Items id state value (items id value state) := by
  cases value with
  | list address => exact items_eq_of_reads (.list address) ▸ Items.list address
  | tuple address => exact items_eq_of_reads (.tuple address) ▸ Items.tuple address
  | dict address => exact items_eq_of_reads (.dict address) ▸ Items.dict address
  | range => exact .range ((cursorCollects_iff_collect _ _).mpr rfl)
  | stringElems => exact .stringElems ((stringElemsCursor_iff ..).mpr rfl)
  | stringElemOrds bytes => exact items_eq_of_reads (.stringElemOrds bytes) ▸ Items.stringElemOrds bytes
  | stringCodepoints ordinal bytes =>
    by_cases isLen : id = .len
    · exact items_eq_of_reads (.noLength isLen) ▸ Items.noLength isLen
    · have ran : Items id state (.stringCodepoints ordinal bytes) _ :=
        .codepoints isLen ((runeCollects_iff ..).mpr rfl)
      exact items_eq_of_reads ran ▸ ran
  | bytesElems payload =>
    by_cases isList : id = .list
    · have ran := Items.bytesElems (state := state) isList ((BytesElems.collects_iff payload _).mpr rfl)
      exact items_eq_of_reads ran ▸ ran
    · have ran : Items id state (.bytesElems payload) _ := .bytesElemsUnsupported isList
      exact items_eq_of_reads ran ▸ ran
  | scalar | string | rawString | bytes | builtin | function | moduleObj | set =>
    exact .invalid (by simp [IsCollection]) rfl (by intro _ eq; cases eq)

theorem truthCursor_eq_of_scans {stop : Bool} {cursor : Cursor} {state : State} {out : Outcome Value}
    (scan : TruthScans stop cursor state out) : truthCursor stop cursor state = out := by
  induction scan with
  | done step => rw [truthCursor, step]
  | decisive step tested =>
    rw [truthCursor, step]
    simp only [tested, Outcome.resume, ite_true]
  | next step tested _ ih =>
    have opposite : (!stop) ≠ stop := by cases stop <;> decide
    rw [truthCursor, step]
    simpa only [tested, Outcome.resume, ite_eq_right opposite] using ih
  | failed step tested =>
    rw [truthCursor, step]
    simp only [tested, Outcome.resume]

theorem scans_truthCursor (stop : Bool) (cursor : Cursor) (state : State) :
    TruthScans stop cursor state (truthCursor stop cursor state) := by
  rw [truthCursor]
  cases step : cursor.advance with
  | none => exact .done step
  | some item =>
    obtain ⟨value, rest⟩ := item
    dsimp only
    cases tested : truth value state with
    | error error next => exact .failed step tested
    | ok flag next =>
      simp only [Outcome.resume]
      by_cases decisive : flag = stop
      · rw [ite_eq_left decisive]
        exact .decisive step (decisive ▸ tested)
      · have opposite : flag = !stop := by cases flag <;> cases stop <;> simp_all
        rw [ite_eq_right decisive]
        exact .next step (opposite ▸ tested) (scans_truthCursor stop rest next)
termination_by cursor.remaining
decreasing_by exact Cursor.advance_decreases step

private theorem quantify_eq_of_quantifies {id : Builtin} {stop : Bool} {state : State}
    {value : Value} {out : Outcome Value} (ran : Quantifies id stop state value out) :
    quantify id stop value state = out := by
  cases ran with
  | runes read tested => simp only [quantify, read, (runeTests_iff ..).mp tested]
  | scan known acquired scan => simpa only [quantify, known, acquired] using truthCursor_eq_of_scans scan
  | nonIterable known rejected => simp only [quantify, known, rejected, ite_true]
  | readError known rejected other => simp only [quantify, known, rejected, ite_eq_right other]

private theorem quantifies_quantify (id : Builtin) (stop : Bool) (state : State) (value : Value) :
    Quantifies id stop state value (quantify id stop value state) := by
  rw [quantify]
  cases view : runeView? value with
  | some pair =>
    obtain ⟨ordinal, cursor⟩ := pair
    exact .runes view ((runeTests_iff ..).mpr rfl)
  | none =>
    cases acquired : acquireIterator value state with
    | ok iterator next =>
      obtain ⟨guard, cursor⟩ := iterator
      exact .scan view acquired (scans_truthCursor stop cursor next)
    | error error next =>
      dsimp only
      by_cases unsupported : error = .notIterable
      · rw [ite_eq_left unsupported]
        exact .nonIterable view (unsupported ▸ acquired)
      · rw [ite_eq_right unsupported]
        exact .readError view acquired unsupported

private theorem scans_finishState {stop : Bool} {cursor : Cursor} {state : State} {out : Outcome Value}
    (scan : TruthScans stop cursor state out) : finishState out = state := by
  induction scan with
  | done => rfl
  | @decisive _ _ value s _ _ tested | @failed _ _ value s _ _ _ tested =>
    simpa only [tested, finishState] using truth_finishState value s
  | @next _ _ value s _ _ _ tested _ ih =>
    exact ih.trans (by simpa only [tested, finishState] using truth_finishState value s)

theorem items_iff (id : Builtin) (state : State) (value : Value) (out : Outcome (List Value)) :
    Items id state value out ↔ items id value state = out :=
  ⟨items_eq_of_reads, fun eq => eq ▸ reads_items id state value⟩

theorem quantifies_iff (id : Builtin) (stop : Bool) (state : State) (value : Value) (out : Outcome Value) :
    Quantifies id stop state value out ↔ quantify id stop value state = out :=
  ⟨quantify_eq_of_quantifies, fun eq => eq ▸ quantifies_quantify id stop state value⟩

theorem quantify_finishState (id : Builtin) (stop : Bool) (state : State) (value : Value) :
    finishState (quantify id stop value state) = state := by
  have unchanged : finishState (acquireIterator value state) = state := by
    cases value <;> simp [acquireIterator, iterationSource, map_finishState, listElements,
      tupleElements, dictEntries, projectCell_finishState] <;> rfl
  rw [quantify]
  cases runeView? value with
  | some pair => cases pair; rfl
  | none =>
    cases acquired : acquireIterator value state with
    | error => simpa only [acquired, finishState] using unchanged
    | ok iterator next =>
      obtain ⟨_, cursor⟩ := iterator
      exact (scans_finishState (scans_truthCursor stop cursor next)).trans
        (by simpa only [acquired, finishState] using unchanged)

theorem extends_iff_extendAt (state : State) (address : Address) (source : Value)
    (out : Outcome Value) : Extends state address source out ↔ extendAt address source state = out := by
  have edits := listEdits_iff_editList state address (extendsFields_iff_extension state source)
  have denote (admitted : isIterable source = true) :
      extendAt address source state = Outcome.resume (extendList address source state)
        (fun () => pure (.scalar .none)) := by
    simp only [extendAt, admitted, ite_true, runBind]
  constructor
  · intro ran
    cases ran with
    | type rejected => simp only [extendAt, rejected, Bool.false_eq_true, ite_false]; rfl
    | edit admitted ran => rw [denote admitted, extendList, (edits _).mp ran]
  · intro equal
    cases admitted : isIterable source with
    | false =>
      rw [← equal]
      simp only [extendAt, admitted, Bool.false_eq_true, ite_false]
      exact .type admitted
    | true =>
      rw [← equal, denote admitted]
      exact .edit admitted ((edits _).mpr rfl)

theorem dictGets_iff_getAt (state : State) (address : Address) (key fallback : Value)
    (out : Outcome Value) : DictGets state address key fallback out ↔ getAt address key fallback state = out := by
  have agree := Comparison.dictionaryLookup_iff state.heap address key
  constructor
  · intro ran
    cases ran with
    | hit read | miss read | failed read => rw [getAt, (agree _).mp read]
  · intro equal
    rw [← equal, getAt]
    cases read : Comparison.lookupDictionary state.heap address key with
    | error => exact .failed ((agree _).mpr read)
    | ok result =>
      cases result with
      | none => exact .miss ((agree _).mpr read)
      | some => exact .hit ((agree _).mpr read)

private theorem clearEdits (state : State) (address : Address) (out : Outcome Unit) :
    ListEdits state address (fun _ replacement => replacement = .ok []) out ↔
      editList address (fun _ => .ok []) state = out :=
  listEdits_iff_editList state address (fun _ _ => eq_comm) out

theorem set_error_preserves {state final : State} {args : Actual} {error : Error}
    (ran : Invokes state .set args (.error error final)) : final = state := by
  cases ran with
  | setEmpty allocated | setOne allocated => cases allocated <;> rfl
  | keyword | extra => rfl
  | missing arity | unaryMissing arity => simp [minArity] at arity
  | unaryExtra arity => simp [maxArity] at arity

theorem invoke_eq_of_invokes {state : State} {id : Builtin} {args : Actual} {out : Outcome Value}
    (h : Invokes state id args out) : invoke id args state = out := by
  cases h with
  | keyword allowed noFormat noSorted noDict noExtremum noInt noFloat noFail noReport noCatch noMatches noFreeze noModule noPrint =>
    cases id <;> first | rfl | exact (allowed _ rfl).elim | exact (noFormat _ rfl).elim |
      exact (noSorted rfl).elim | exact (noDict rfl).elim | exact (noExtremum _ rfl).elim |
      exact (noInt rfl).elim | exact (noFloat rfl).elim | exact (noFail rfl).elim | exact (noPrint rfl).elim |
      (rename_i host; cases host <;> first
        | rfl | exact (noReport rfl).elim | exact (noCatch rfl).elim | exact (noMatches rfl).elim
        | exact (noFreeze rfl).elim | exact (noModule rfl).elim)
  | missing h =>
    cases id with
    | host host => cases host <;> first | rfl | simp [minArity] at h
    | _ => simp_all [minArity] <;> rfl
  | unaryMissing h =>
    cases id with
    | host host => cases host <;> simp_all [minArity] <;> rfl
    | _ => simp_all [minArity] <;> rfl
  | @extra id first second rest excluded arity noFormat noExtremum noFail =>
    cases id with
    | fail => exact (noFail rfl).elim
    | extremum => exact (noExtremum _ rfl).elim
    | intConvert => cases rest <;> simp_all [maxArity] <;> rfl
    | stringFormat => exact (noFormat _ rfl).elim
    | zip => exact (arity.2.1 rfl).elim
    | sorted => exact (arity.2.2.1 rfl).elim
    | print => exact (arity.2.2.2 rfl).elim
    | dict => rfl
    | listIndex | stringAffix | stringSearch | stringReplace =>
      rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp_all [invoke, maxArity]
      rfl
    | enumerate => cases rest <;> simp_all [invoke, maxArity] <;> rfl
    | host host =>
      cases host with
      | floatEq => cases rest <;> simp_all [invoke, maxArity] <;> rfl
      | «matches» => cases rest <;> simp_all [invoke, maxArity] <;> rfl
      | report | catchError | freeze | makeModule | makeObject => rfl
    | dictGet address | dictPop address | dictSetDefault address | listInsert address | stringSplit _ address =>
      cases rest <;> simp_all [invoke, maxArity]
      rfl
    | _ => simp_all [invoke] <;> rfl
  | unaryExtra arity =>
    cases id with
    | host host => cases host <;> simp [maxArity] at arity <;> rfl
    | _ => simp_all [maxArity] <;> rfl
  | bool => exact runMap _ _ _
  | @lenSetDisabled address disabled =>
    change lenSetAt address state = _
    simp [lenSetAt, disabled]
  | @lenSet address _ enabled observed =>
    change lenSetAt address state = _
    simp [lenSetAt, enabled, (GoSet.Runtime.observes_iff ..).mp observed]
  | @lenCollection value out noString noRawString noStringElems noStringElemOrds noRange noBytes noSet reads =>
    have read := items_eq_of_reads reads
    cases value with
    | string => exact (noString _ rfl).elim
    | rawString => exact (noRawString _ rfl).elim
    | stringElems => exact (noStringElems _ rfl).elim
    | stringElemOrds => exact (noStringElemOrds _ rfl).elim
    | range => exact (noRange _ rfl).elim
    | bytes => exact (noBytes _ rfl).elim
    | set => exact (noSet _ rfl).elim
    | _ => exact (runMap (countValue ∘ List.length) _ state).trans (by rw [read]; rfl)
  | list reads => exact (runBind _ allocate state).trans (by rw [items_eq_of_reads reads])
  | tuple reads => exact (runBind _ allocateTuple state).trans (by rw [items_eq_of_reads reads])
  | @absFloat input output magnitude =>
    rw [← (absolute_iff_abs input output).mp magnitude]
    rfl
  | @absType value noInt noFloat =>
    cases value with
    | scalar value => cases value <;> simp_all <;> rfl
    | _ => rfl
  | any ran | all ran => exact quantify_eq_of_quantifies ran
  | enumerateOne ran | enumerateTwo ran => exact (enumerates_iff ..).mp ran
  | reversed ran => exact (reverses_iff ..).mp ran
  | sorted ran => exact (sorts_iff ..).mp ran
  | extremum ran => exact (extremumCalls_iff ..).mp ran
  | hash ran => exact (hashes_iff ..).mp ran
  | ord ran => exact (ordinals_iff ..).mp ran
  | @hostFloatEq left right result ran =>
    change fromExcept (FloatEq.pair left right) state = fromExcept result state
    rw [(FloatEq.pair_iff ..).mp ran]
  | intConvert ran => exact (intCalls_iff ..).mp ran
  | floatConvert ran => exact (floatCalls_iff ..).mp ran
  | bytesConvert ran => exact (bytesCalls_iff ..).mp ran
  | fail ran => exact (failCalls_iff ..).mp ran
  | print ran => exact congrArg Print.Native.asOutcome ((Print.Delivery.delivers_iff ..).mp ran)
  | report ran => exact (Report.call_iff ..).mp ran
  | catchBare => rfl
  | «matches» called => exact (Matches.call_iff ..).mp called
  | freeze called => exact (Freeze.call_iff ..).mp called
  | makeModule called => exact (ModuleObject.call_iff ..).mp called
  | makeObject allocated => exact (HostObject.allocates_iff ..).mp allocated
  | dict ran => exact (constructsDict_iff ..).mp ran
  | @zip values out ran =>
    have agreed := (zips_iff state values out).mp ran
    rcases values with _ | ⟨_, _ | _⟩ <;> exact agreed
  | setAdd ran => exact (GoSet.adds_iff ..).mp ran
  | setDiscard ran => exact (GoSet.discards_iff ..).mp ran
  | setRemove ran => exact (GoSet.removes_iff ..).mp ran
  | setClear ran => exact (GoSet.clears_iff ..).mp ran
  | setPop ran => exact (GoSet.pops_iff ..).mp ran
  | setUnionZero ran | setUnionOne ran => exact (GoSet.unions_iff ..).mp ran
  | setIntersection ran => exact (GoSet.intersections_iff ..).mp ran
  | setDifference ran => exact (GoSet.differences_iff ..).mp ran
  | setSymmetricDifference ran => exact (GoSet.symmetricDifferences_iff ..).mp ran
  | setSuperset ran => exact (GoSet.supersetRuns_iff ..).mp ran
  | setSubset ran => exact (GoSet.subsetRuns_iff ..).mp ran
  | setUpdateZero ran | setUpdateOne ran => exact (GoSet.updates_iff ..).mp ran
  | listAppend ran => exact congrArg appendMethodResult ((appends_iff_appendAt ..).mp ran)
  | listExtend ran => exact (extends_iff_extendAt ..).mp ran
  | listPopLast ran | listPopAt ran => exact (listPops_iff_popListAt ..).mp ran
  | listInsert ran => exact (listInserts_iff_insertListAt ..).mp ran
  | listRemove ran => exact (listRemoves_iff_removeListAt ..).mp ran
  | listIndex ran | listIndexFrom ran | listIndexBetween ran => exact (listIndexes_iff_indexListAt ..).mp ran
  | stringAffix ran | stringAffixFrom ran | stringAffixBetween ran => exact (stringAffixes_iff_stringAffixAt ..).mp ran
  | stringSearch ran | stringSearchFrom ran | stringSearchBetween ran =>
    exact (stringSearches_iff_stringSearchAt ..).mp ran
  | stringPartition ran => exact (stringPartitions_iff_stringPartitionAt ..).mp ran
  | stringRemoveAffix ran => exact (stringAffixRemovals_iff_stringRemoveAffixAt ..).mp ran
  | stringReplace ran | stringReplaceLimited ran => exact (stringReplaces_iff_stringReplaceAt ..).mp ran
  | stringSplitDefault ran | stringSplitSeparator ran | stringSplitLimited ran =>
    exact (stringSplits_iff_stringSplitAt ..).mp ran
  | setEmpty ran | setOne ran => exact (GoSet.Runtime.allocates_iff ..).mp ran
  | stringRender ran => exact stringRenderCallAt_eq_of_renders state ran
  | stringJoin ran => exact (stringJoins_iff_stringJoinAt ..).mp ran
  | stringIsSpace ran => exact (stringSpaceTests_iff_stringIsSpace ..).mp ran
  | stringCharacter ran => exact (stringCharacterTests_iff_stringHasCharacterClass ..).mp ran
  | stringCase ran => exact (stringCaseTests_iff_stringCasePredicate ..).mp ran
  | stringCaseConversion ran => exact (stringCaseConversions_iff_stringCaseConversionAt ..).mp ran
  | stringSplitLinesDefault ran | stringSplitLinesKeepEnds ran =>
    exact (stringSplitLines_iff_stringSplitLinesAt ..).mp ran
  | stringStripDefault ran | stringStripCutset ran => exact (stringStrips_iff_stringStripAt ..).mp ran
  | listClear ran => simp only [invoke, clearAt, runBind, (clearEdits ..).mp ran]
  | dictClear ran => simp only [invoke, clearDictAt, runBind, (dictClears_iff_clearDict ..).mp ran]
  | dictGet ran | dictGetDefault ran => exact (dictGets_iff_getAt ..).mp ran
  | dictPop ran | dictPopDefault ran => exact (dictPops_iff_popAt ..).mp ran
  | dictSetDefault ran | dictSetDefaultValue ran => exact (dictSetDefaults_iff_setDefaultAt ..).mp ran
  | dictPopItem ran => exact (dictPopItems_iff_popItemAt ..).mp ran
  | dictUpdate ran => exact (dictUpdates_iff_updateCall ..).mp ran
  | stringFormat ran => exact formatAt_eq_of_formats state ran
  | dictSnapshot ran => exact (snapshots_iff_snapshotAt ..).mp ran
  | _ => rfl

theorem invokes_invoke (state : State) (id : Builtin) (args : Actual) :
    Invokes state id args (invoke id args state) := by
  by_cases format : ∃ template, id = .stringFormat template
  · obtain ⟨template, rfl⟩ := format
    exact .stringFormat ((formats_iff_formatQuery ..).mpr rfl)
  have noFormat (template : Array UInt8) : id ≠ .stringFormat template :=
    fun equality => format ⟨template, equality⟩
  by_cases update : ∃ address, id = .dictUpdate address
  · obtain ⟨address, rfl⟩ := update
    exact .dictUpdate ((dictUpdates_iff_updateCall ..).mpr rfl)
  have regular (address : Address) : id ≠ .dictUpdate address := fun equality => update ⟨address, equality⟩
  by_cases isSorted : id = .sorted
  · subst id
    exact .sorted ((sorts_iff state args _).mpr rfl)
  have noSorted := isSorted
  by_cases noDict : id = .dict
  · subst id
    exact .dict ((constructsDict_iff ..).mpr rfl)
  by_cases extremum : ∃ kind, id = .extremum kind
  · obtain ⟨kind, rfl⟩ := extremum
    exact .extremum ((extremumCalls_iff ..).mpr rfl)
  have noExtremum (kind : ExtremumKind) : id ≠ .extremum kind := fun eq => extremum ⟨kind, eq⟩
  by_cases noInt : id = .intConvert
  · subst id
    exact .intConvert ((intCalls_iff ..).mpr rfl)
  by_cases noFloat : id = .floatConvert
  · subst id
    exact .floatConvert ((floatCalls_iff ..).mpr rfl)
  by_cases noBytes : id = .bytesConvert
  · subst id
    exact .bytesConvert ((bytesCalls_iff ..).mpr rfl)
  by_cases noFail : id = .fail
  · subst id
    exact .fail ((failCalls_iff ..).mpr rfl)
  by_cases noPrint : id = .print
  · subst id
    exact .print ((Print.Delivery.delivers_iff ..).mpr rfl)
  by_cases noReport : id = .host .report
  · subst id
    exact .report ((Report.call_iff ..).mpr rfl)
  by_cases noCatch : id = .host .catchError
  · subst id
    exact .catchBare
  by_cases noMatches : id = .host .matches
  · subst id
    exact .matches ((Matches.call_iff ..).mpr rfl)
  by_cases noFreeze : id = .host .freeze
  · subst id
    exact .freeze ((Freeze.call_iff ..).mpr rfl)
  by_cases noModule : id = .host .makeModule
  · subst id
    exact .makeModule ((ModuleObject.call_iff ..).mpr rfl)
  obtain ⟨positional, keywords⟩ := args
  cases keywords with
  | cons entry rest =>
    cases entry
    cases id <;> first
      | exact (noSorted rfl).elim
      | exact .keyword regular noFormat noSorted noDict noExtremum noInt noFloat noFail noReport noCatch noMatches noFreeze noModule noPrint
      | exact (noPrint rfl).elim
      | exact (noInt rfl).elim
      | exact (noFloat rfl).elim
      | exact (noFail rfl).elim
      | exact (noExtremum _ rfl).elim
      | exact (noDict rfl).elim
      | exact (regular _ rfl).elim
      | exact (noFormat _ rfl).elim
      | (rename_i host; cases host <;> first
          | exact .keyword regular noFormat noSorted noDict noExtremum noInt noFloat noFail noReport noCatch noMatches noFreeze noModule noPrint
          | exact (noReport rfl).elim
          | exact (noCatch rfl).elim
          | exact (noMatches rfl).elim
          | exact (noFreeze rfl).elim | exact (noModule rfl).elim)
  | nil =>
    cases positional with
    | nil =>
      cases id with
      | bool => exact .emptyBool
      | list => exact .emptyList
      | tuple => exact .emptyTuple
      | zip => exact .zip ((zips_iff state [] _).mpr rfl)
      | sorted => exact (noSorted rfl).elim
      | extremum => exact (noExtremum _ rfl).elim
      | intConvert => exact (noInt rfl).elim
      | floatConvert => exact (noFloat rfl).elim
      | bytesConvert => exact (noBytes rfl).elim
      | fail => exact (noFail rfl).elim
      | print => exact (noPrint rfl).elim
      | host host => cases host <;> first
          | exact .missing (by simp [minArity]) | exact (noReport rfl).elim | exact (noCatch rfl).elim
          | exact (noMatches rfl).elim | exact (noFreeze rfl).elim | exact (noModule rfl).elim
          | exact .makeObject .fresh
      | dict => exact (noDict rfl).elim
      | set => exact .setEmpty ((GoSet.Runtime.allocates_iff ..).mpr rfl)
      | setClear => exact .setClear ((GoSet.clears_iff ..).mpr rfl)
      | setPop => exact .setPop ((GoSet.pops_iff ..).mpr rfl)
      | setUnion => exact .setUnionZero ((GoSet.unions_iff ..).mpr rfl)
      | setUpdate => exact .setUpdateZero ((GoSet.updates_iff ..).mpr rfl)
      | listClear =>
        simp only [invoke, clearAt, runBind]
        exact .listClear ((clearEdits ..).mpr rfl)
      | listPop => exact .listPopLast ((listPops_iff_popListAt ..).mpr rfl)
      | dictClear =>
        simp only [invoke, clearDictAt, runBind]
        exact .dictClear ((dictClears_iff_clearDict ..).mpr rfl)
      | dictPopItem => exact .dictPopItem ((dictPopItems_iff_popItemAt ..).mpr rfl)
      | dictUpdate => exact (regular _ rfl).elim
      | stringFormat => exact (noFormat _ rfl).elim
      | dictSnapshot => exact .dictSnapshot ((snapshots_iff_snapshotAt ..).mpr rfl)
      | stringSplit => exact .stringSplitDefault ((stringSplits_iff_stringSplitAt ..).mpr rfl)
      | stringSplitLines => exact .stringSplitLinesDefault ((stringSplitLines_iff_stringSplitLinesAt ..).mpr rfl)
      | stringStrip => exact .stringStripDefault ((stringStrips_iff_stringStripAt ..).mpr rfl)
      | bytesElems => exact .bytesElems
      | stringElems => exact .stringElems
      | stringElemOrds => exact .stringElemOrds
      | stringCodepoints => exact .stringCodepoints
      | stringIsSpace => exact .stringIsSpace ((stringSpaceTests_iff_stringIsSpace ..).mpr rfl)
      | stringCharacter => exact .stringCharacter ((stringCharacterTests_iff_stringHasCharacterClass ..).mpr rfl)
      | stringCase => exact .stringCase ((stringCaseTests_iff_stringCasePredicate ..).mpr rfl)
      | stringCaseConversion =>
        exact .stringCaseConversion ((stringCaseConversions_iff_stringCaseConversionAt ..).mpr rfl)
      | _ => exact .missing (by simp [minArity])
    | cons value tail =>
      cases tail with
      | cons second rest =>
        cases id with
        | range =>
          rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩
          · exact .rangeTwo
          · exact .rangeThree
          · exact .rangeExtra
        | zip => exact .zip ((zips_iff state (value :: second :: rest) _).mpr rfl)
        | sorted => exact (noSorted rfl).elim
        | extremum => exact (noExtremum _ rfl).elim
        | intConvert => exact (noInt rfl).elim
        | floatConvert => exact (noFloat rfl).elim
        | bytesConvert => exact (noBytes rfl).elim
        | fail => exact (noFail rfl).elim
        | print => exact (noPrint rfl).elim
        | host host =>
          cases host with
          | report => exact (noReport rfl).elim
          | catchError => exact (noCatch rfl).elim
          | «matches» => exact (noMatches rfl).elim
          | freeze => exact (noFreeze rfl).elim
          | makeModule => exact (noModule rfl).elim
          | makeObject => exact .extra (by simp) (by simp [maxArity]) noFormat noExtremum noFail
          | floatEq =>
            cases rest with
            | nil => exact .hostFloatEq ((FloatEq.pair_iff ..).mpr rfl)
            | cons => exact .extra (by simp) (by simp [maxArity]) noFormat noExtremum noFail
        | dict => exact (noDict rfl).elim
        | enumerate =>
          cases rest with
          | nil => exact .enumerateTwo ((enumerates_iff ..).mpr rfl)
          | cons => exact .extra (by simp) (by simp [maxArity]) noFormat noExtremum noFail
        | listIndex =>
          rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩
          · exact .listIndexFrom ((listIndexes_iff_indexListAt ..).mpr rfl)
          · exact .listIndexBetween ((listIndexes_iff_indexListAt ..).mpr rfl)
          · refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | stringAffix =>
          rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩
          · exact .stringAffixFrom ((stringAffixes_iff_stringAffixAt ..).mpr rfl)
          · exact .stringAffixBetween ((stringAffixes_iff_stringAffixAt ..).mpr rfl)
          · refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | stringSearch =>
          rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩
          · exact .stringSearchFrom ((stringSearches_iff_stringSearchAt ..).mpr rfl)
          · exact .stringSearchBetween ((stringSearches_iff_stringSearchAt ..).mpr rfl)
          · refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | stringReplace =>
          rcases rest with _ | ⟨_, _ | ⟨_, _⟩⟩
          · exact .stringReplace ((stringReplaces_iff_stringReplaceAt ..).mpr rfl)
          · exact .stringReplaceLimited ((stringReplaces_iff_stringReplaceAt ..).mpr rfl)
          · refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | stringSplit =>
          cases rest with
          | nil => exact .stringSplitLimited ((stringSplits_iff_stringSplitAt ..).mpr rfl)
          | cons =>
            refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | dictGet =>
          cases rest with
          | nil => exact .dictGetDefault ((dictGets_iff_getAt ..).mpr rfl)
          | cons =>
            refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | dictPop =>
          cases rest with
          | nil => exact .dictPopDefault ((dictPops_iff_popAt ..).mpr rfl)
          | cons =>
            refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | dictSetDefault =>
          cases rest with
          | nil => exact .dictSetDefaultValue ((dictSetDefaults_iff_setDefaultAt ..).mpr rfl)
          | cons =>
            refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | listInsert =>
          cases rest with
          | nil => exact .listInsert ((listInserts_iff_insertListAt ..).mpr rfl)
          | cons =>
            refine .extra ?_ ?_ noFormat noExtremum noFail
            · intro h; cases h
            · simp [maxArity]
        | stringFormat => exact (noFormat _ rfl).elim
        | _ =>
          refine .extra ?_ ?_ noFormat noExtremum noFail
          · intro h; cases h
          · simp [maxArity]
      | nil =>
        cases id with
        | bool =>
          change Invokes state .bool ⟨[value], []⟩ ((boolValue <$> truth value) state)
          rw [runMap]
          exact .bool
        | type => exact .type
        | hash => exact .hash ((hashes_iff ..).mpr rfl)
        | ord => exact .ord ((ordinals_iff ..).mpr rfl)
        | host host => cases host <;> first
            | exact .unaryMissing (by decide) | exact .unaryExtra (by simp [maxArity])
            | exact (noReport rfl).elim | exact (noCatch rfl).elim
            | exact (noMatches rfl).elim | exact (noFreeze rfl).elim | exact (noModule rfl).elim
        | list =>
          change Invokes state .list ⟨[value], []⟩ ((items .list value >>= allocate) state)
          rw [runBind]
          exact .list (reads_items .list state value)
        | tuple =>
          change Invokes state .tuple ⟨[value], []⟩ ((items .tuple value >>= allocateTuple) state)
          rw [runBind]
          exact .tuple (reads_items .tuple state value)
        | set => exact .setOne ((GoSet.Runtime.allocates_iff ..).mpr rfl)
        | setUnion => exact .setUnionOne ((GoSet.unions_iff ..).mpr rfl)
        | setIntersection => exact .setIntersection ((GoSet.intersections_iff ..).mpr rfl)
        | setDifference => exact .setDifference ((GoSet.differences_iff ..).mpr rfl)
        | setSymmetricDifference => exact .setSymmetricDifference ((GoSet.symmetricDifferences_iff ..).mpr rfl)
        | setSuperset => exact .setSuperset ((GoSet.supersetRuns_iff ..).mpr rfl)
        | setSubset => exact .setSubset ((GoSet.subsetRuns_iff ..).mpr rfl)
        | setUpdate => exact .setUpdateOne ((GoSet.updates_iff ..).mpr rfl)
        | range => exact .rangeOne
        | enumerate => exact .enumerateOne ((enumerates_iff ..).mpr rfl)
        | reversed => exact .reversed ((reverses_iff ..).mpr rfl)
        | zip => exact .zip ((zips_iff state [value] _).mpr rfl)
        | sorted => exact (noSorted rfl).elim
        | extremum => exact (noExtremum _ rfl).elim
        | intConvert => exact (noInt rfl).elim
        | floatConvert => exact (noFloat rfl).elim
        | bytesConvert => exact (noBytes rfl).elim
        | fail => exact (noFail rfl).elim
        | print => exact (noPrint rfl).elim
        | dict => exact (noDict rfl).elim
        | any => exact .any (quantifies_quantify .any true state value)
        | all => exact .all (quantifies_quantify .all false state value)
        | setAdd => exact .setAdd ((GoSet.adds_iff ..).mpr rfl)
        | setDiscard => exact .setDiscard ((GoSet.discards_iff ..).mpr rfl)
        | setRemove => exact .setRemove ((GoSet.removes_iff ..).mpr rfl)
        | listAppend => exact .listAppend ((appends_iff_appendAt ..).mpr rfl)
        | listExtend => exact .listExtend ((extends_iff_extendAt ..).mpr rfl)
        | listPop => exact .listPopAt ((listPops_iff_popListAt ..).mpr rfl)
        | listInsert | stringReplace => exact .unaryMissing (by simp [minArity])
        | listRemove => exact .listRemove ((listRemoves_iff_removeListAt ..).mpr rfl)
        | listIndex => exact .listIndex ((listIndexes_iff_indexListAt ..).mpr rfl)
        | stringAffix => exact .stringAffix ((stringAffixes_iff_stringAffixAt ..).mpr rfl)
        | stringSearch => exact .stringSearch ((stringSearches_iff_stringSearchAt ..).mpr rfl)
        | boundSearch => exact .unpreparedSearch
        | stringPartition => exact .stringPartition ((stringPartitions_iff_stringPartitionAt ..).mpr rfl)
        | stringSplit => exact .stringSplitSeparator ((stringSplits_iff_stringSplitAt ..).mpr rfl)
        | stringRender => exact .stringRender ((callStringRenders_iff ..).mpr rfl)
        | stringJoin => exact .stringJoin ((stringJoins_iff_stringJoinAt ..).mpr rfl)
        | stringSplitLines => exact .stringSplitLinesKeepEnds ((stringSplitLines_iff_stringSplitLinesAt ..).mpr rfl)
        | stringStrip => exact .stringStripCutset ((stringStrips_iff_stringStripAt ..).mpr rfl)
        | stringRemoveAffix =>
          exact .stringRemoveAffix ((stringAffixRemovals_iff_stringRemoveAffixAt ..).mpr rfl)
        | setClear | setPop | listClear | dictClear | dictPopItem | dictSnapshot | stringIsSpace | stringCharacter
        | stringCase | stringCaseConversion | stringElems | stringElemOrds | stringCodepoints | bytesElems =>
          exact .unaryExtra rfl
        | dictGet => exact .dictGet ((dictGets_iff_getAt ..).mpr rfl)
        | dictPop => exact .dictPop ((dictPops_iff_popAt ..).mpr rfl)
        | dictSetDefault => exact .dictSetDefault ((dictSetDefaults_iff_setDefaultAt ..).mpr rfl)
        | dictUpdate => exact (regular _ rfl).elim
        | stringFormat => exact (noFormat _ rfl).elim
        | abs =>
          cases value with
          | scalar value =>
            cases value with
            | int => exact .absInt
            | float x => exact .absFloat ((absolute_iff_abs x _).mpr rfl)
            | _ => exact .absType (by intro _ equality; cases equality) (by intro _ equality; cases equality)
          | _ => exact .absType (by intro _ equality; cases equality) (by intro _ equality; cases equality)
        | len =>
          cases value with
          | string => exact .lenString
          | range => exact .lenRange
          | rawString => exact .lenRawString
          | bytes => exact .lenBytes
          | stringElems => exact .lenStringElems
          | stringElemOrds => exact .lenStringElemOrds
          | set address =>
            change Invokes state .len ⟨[.set address], []⟩ (lenSetAt address state)
            cases enabled : state.setCardinality
            · simpa [lenSetAt, enabled] using Invokes.lenSetDisabled (address := address) enabled
            · simpa [lenSetAt, enabled] using
                Invokes.lenSet enabled ((GoSet.Runtime.observes_iff state.heap address _).mpr rfl)
          | scalar | list | tuple | dict | function | moduleObj | builtin | stringCodepoints | bytesElems =>
            change Invokes state .len ⟨[_], []⟩ (((countValue ∘ List.length) <$> items .len _) state)
            rw [runMap]
            exact .lenCollection (by intro _ equality; cases equality)
              (by intro _ equality; cases equality) (by intro _ equality; cases equality)
              (by intro _ equality; cases equality) (by intro _ equality; cases equality)
              (by intro _ equality; cases equality) (by intro _ equality; cases equality) (reads_items .len state _)

theorem invokesBoolBytes_iff (state : State) (payload : Array UInt8) (out : Outcome Value) :
    Invokes state .bool ⟨[.bytes payload], []⟩ out ↔
      ∃ flag, BytesTruth state payload (.ok flag state) ∧ out = .ok (boolValue flag) state := by
  have run : invoke .bool ⟨[.bytes payload], []⟩ state = .ok (boolValue (!payload.isEmpty)) state := rfl
  constructor
  · intro h
    exact ⟨_, (bytesTruth_iff ..).mpr rfl, (invoke_eq_of_invokes h).symm.trans run⟩
  · rintro ⟨flag, h, rfl⟩
    have eqFlag : (!payload.isEmpty) = flag := by
      injection (bytesTruth_iff ..).mp h
    rw [← eqFlag, ← run]
    exact invokes_invoke ..

theorem invokesBinaryStr_iff (state : State) (payload : Array UInt8) (out : Outcome Value) :
    Invokes state (.stringRender .str) ⟨[.bytes payload], []⟩ out ↔
      ∃ converted, BinaryStr.Converts payload converted ∧ out = fromExcept converted state := by
  constructor
  · intro h
    exact ⟨_, (BinaryStr.converts_iff ..).mpr rfl, (invoke_eq_of_invokes h).symm⟩
  · rintro ⟨_, h, rfl⟩
    rw [← (BinaryStr.converts_iff ..).mp h]
    exact invokes_invoke ..

theorem invokesBinaryRepr_iff (state : State) (payload : Array UInt8) (out : Outcome Value) :
    Invokes state (.stringRender .repr) ⟨[.bytes payload], []⟩ out ↔
      ∃ rendered, BinaryRepr.Renders payload rendered ∧ out = fromExcept rendered state := by
  constructor
  · intro h
    exact ⟨_, (BinaryRepr.renders_iff ..).mpr rfl, (invoke_eq_of_invokes h).symm⟩
  · rintro ⟨_, h, rfl⟩
    rw [← (BinaryRepr.renders_iff ..).mp h]
    exact invokes_invoke ..

end Silmaril.Proofs.Languages.Starlark.Functions.Builtins
