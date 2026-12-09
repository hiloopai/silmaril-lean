module

public import Silmaril.Languages.Starlark.Functions.Builtins.Operational.Defs
public import Silmaril.Languages.Starlark.Functions.Builtins.DictionaryUpdate.Thms
import Silmaril.Languages.Starlark.Functions.Builtins.StringHash.Thms
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Eval
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.DictionaryMutation
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ListIndexMutation
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.ListSearch
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringAffix
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSearch.Count
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCase
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCaseConversion
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCaseConversion.Unicode
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringCharacter
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringJoin
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringPartition
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringRemoveAffix
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringReplace
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSplit
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringSplitLines
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringStrip
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.StringWhitespace
import Silmaril.Proofs.Languages.Starlark.Functions.Builtins.Snapshots

public section

namespace Silmaril.Languages.Starlark.Functions.Builtins

open Lists
open Lists.Iteration (Cursor BytesTruth finishState)

/-- The one-positional-argument `bool` call lifts binary truth without changing
its reached state. Keyword and arity rejection stay in the ordinary intake. -/
theorem invokesBoolBytes_iff (state : State) (payload : Array UInt8) (out : Outcome Lists.Value) :
    Invokes state .bool ⟨[.bytes payload], []⟩ out ↔
      ∃ flag, BytesTruth state payload (.ok flag state) ∧ out = .ok (boolValue flag) state :=
  Proofs.Languages.Starlark.Functions.Builtins.invokesBoolBytes_iff state payload out

/-- Exact success or fault and full reached state at the direct binary `str` call. -/
theorem invokesBinaryStr_iff (state : State) (payload : Array UInt8) (out : Outcome Lists.Value) :
    Invokes state (.stringRender .str) ⟨[.bytes payload], []⟩ out ↔
      ∃ converted, BinaryStr.Converts payload converted ∧ out = fromExcept converted state :=
  Proofs.Languages.Starlark.Functions.Builtins.invokesBinaryStr_iff state payload out

/-- Direct `repr` uses a prefixed quote of the original binary payload and
returns or refuses it without changing the reached state. -/
theorem invokesBinaryRepr_iff (state : State) (payload : Array UInt8) (out : Outcome Lists.Value) :
    Invokes state (.stringRender .repr) ⟨[.bytes payload], []⟩ out ↔
      ∃ rendered, BinaryRepr.Renders payload rendered ∧ out = fromExcept rendered state :=
  Proofs.Languages.Starlark.Functions.Builtins.invokesBinaryRepr_iff state payload out

/-- Dispatch the saved byte view after all operands have been evaluated and expanded. -/
theorem invokeElemOrds_exact (bytes : Array UInt8) (actual : Actual) (state : State) :
    invoke (.stringElemOrds bytes) actual state =
      match actual.keywords, actual.positional with
      | (name, _) :: _, _ => .error (.builtinKeyword (.stringElemOrds bytes) name) state
      | [], [] => .ok (.stringElemOrds bytes) state
      | [], args => .error (.builtinArity (.stringElemOrds bytes) 0 0 args.length) state := by
  rcases actual with ⟨positional, _ | ⟨⟨name, value⟩, keywords⟩⟩
  · rcases positional with _ | ⟨one, _ | ⟨two, rest⟩⟩ <;> rfl
  · rfl

/-- Cursor rules agree with the exact reached truth tests, result or error, and state. -/
theorem truthScans_iff_truthCursor (stop : Bool) (cursor : Cursor) (state : State) (out : Outcome Lists.Value) :
    TruthScans stop cursor state out ↔ truthCursor stop cursor state = out :=
  ⟨Proofs.Languages.Starlark.Functions.Builtins.truthCursor_eq_of_scans,
    fun h => h ▸ Proofs.Languages.Starlark.Functions.Builtins.scans_truthCursor stop cursor state⟩

/-- Collection rules give the exact fields or fault and reached state. In
particular a codepoint view does not advertise a length. -/
theorem items_iff (id : Builtin) (state : State) (value : Lists.Value) (out : Outcome (List Lists.Value)) :
    Items id state value out ↔ items id value state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.items_iff id state value out

/-- The variable-width branch uses the same short-circuit outcome contract
as the counted branch, without a remaining-yield count. -/
theorem quantifies_iff (id : Builtin) (stop : Bool) (state : State) (value : Lists.Value) (out : Outcome Lists.Value) :
    Quantifies id stop state value out ↔ quantify id stop value state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.quantifies_iff id stop state value out

/-- The quantifiers preserve the entire state reached by operand evaluation, even on error. -/
theorem quantify_finishState (id : Builtin) (stop : Bool) (state : State) (value : Lists.Value) :
    finishState (quantify id stop value state) = state :=
  Proofs.Languages.Starlark.Functions.Builtins.quantify_finishState id stop state value

/-- Bound extend checks source type before the guard and acquires the
snapshot only when the edit reaches its field computation. -/
theorem extends_iff_extendAt (state : State) (address : Address) (source : Lists.Value)
    (out : Outcome Lists.Value) : Extends state address source out ↔ extendAt address source state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.extends_iff_extendAt state address source out

/-- Canonical hits, misses and errors give the exact outcome of a bound get. -/
theorem dictGets_iff_getAt (state : State) (address : Address) (key fallback : Lists.Value)
    (out : Outcome Lists.Value) : DictGets state address key fallback out ↔ getAt address key fallback state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.dictGets_iff_getAt state address key fallback out

/-- The snapshot rules agree on errors and the exact allocated store. -/
theorem snapshots_iff_snapshotAt (state : State) (address : Address) (kind : DictSnapshot)
    (out : Outcome Lists.Value) : Snapshots state address kind out ↔ snapshotAt kind address state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.snapshots_iff_snapshotAt state address kind out

/-- A successful snapshot preserves the old heap and appends the precise
outer list and any ordered pair cells. -/
theorem snapshots_layout {state final : State} {address : Address} {kind : DictSnapshot}
    {rows : List Entry} {value : Lists.Value}
    (read : Comparison.dictionaryEntries state.heap address = .ok rows)
    (ran : Snapshots state address kind (.ok value final)) :
    value = .list (snapshotListAddress kind state.heap.size rows) ∧
      final.heap.size = snapshotListAddress kind state.heap.size rows + 1 ∧
      (∀ index, index < state.heap.size → final.heap[index]? = state.heap[index]?) ∧
      SnapshotLayout kind state.heap.size rows final.heap :=
  Proofs.Languages.Starlark.Functions.Builtins.snapshots_layout read ran

/-- Editing the pre-existing receiver preserves the snapshot's list order
and pair fields. Their child references retain their ordinary heap behavior. -/
theorem SnapshotLayout.after_edit {kind : DictSnapshot} {base : Address} {rows : List Entry}
    {state final : State} {receiver : Address} {edit : Contents → Except Error Contents}
    (layout : SnapshotLayout kind base rows state.heap) (older : receiver < base)
    (ran : editCell receiver edit state = .ok () final) :
    SnapshotLayout kind base rows final.heap :=
  Proofs.Languages.Starlark.Functions.Builtins.snapshotLayout_after_edit layout older ran

/-- The ordered deletion judgment matches canonical lookup and the
survivors left by removing the first matching row. -/
theorem erasesEntry_iff (code : Key) (rows : List Entry) (found : Option Entry) (survivors : List Entry) :
    ErasesEntry code rows found survivors ↔
      findEntry code rows = found ∧ eraseEntry code rows = survivors :=
  Proofs.Languages.Starlark.Functions.Builtins.erasesEntry_iff code rows found survivors

/-- Pop agrees through guard checks, key validation, ordered removal and default selection. -/
theorem dictPops_iff_popAt (state : State) (address : Address) (key : Lists.Value)
    (fallback : Option Lists.Value) (out : Outcome Lists.Value) :
    DictPops state address key fallback out ↔ popAt address key fallback state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.dictPops_iff_popAt state address key fallback out

/-- Setdefault's read, guards on a miss and retained key order agree exactly with denotation. -/
theorem dictSetDefaults_iff_setDefaultAt (state : State) (address : Address) (key fallback : Lists.Value)
    (out : Outcome Lists.Value) : DictSetDefaults state address key fallback out ↔ setDefaultAt address key fallback state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.dictSetDefaults_iff_setDefaultAt state address key fallback out

/-- Popitem agrees on head selection, guard errors, and the allocated pair
in the exact post-deletion store. -/
theorem dictPopItems_iff_popItemAt (state : State) (address : Address) (out : Outcome Lists.Value) :
    DictPopItems state address out ↔ popItemAt address state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.dictPopItems_iff_popItemAt state address out

/-- List pop agrees on index validation, the first guard error, and the
original value and exact reached store after removal. -/
theorem listPops_iff_popListAt (state : State) (address : Address) (index : Option Lists.Value) (out : Outcome Lists.Value) :
    ListPops state address index out ↔ popListAt address index state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.listPops_iff_popListAt state address index out

/-- Insertion agrees on conversion, guard priority, clipping and the
retained references in the full reached store. -/
theorem listInserts_iff_insertListAt (state : State) (address : Address) (index value : Lists.Value)
    (out : Outcome Lists.Value) :
    ListInserts state address index value out ↔ insertListAt address index value state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.listInserts_iff_insertListAt state address index value out

/-- The bounded search returns the first match or the first reached comparison failure. -/
theorem listSearches_iff_listSearch (heap : Heap) (needle : Lists.Value) (position : Nat) (fields : List Lists.Value)
    (out : Except Error (Option Nat)) :
    ListSearches heap needle position fields out ↔ listSearch heap needle position fields = out :=
  Proofs.Languages.Starlark.Functions.Builtins.listSearches_iff_listSearch heap needle position fields out

/-- Removal agrees on guard priority, search, survivor order, and the reached store. -/
theorem listRemoves_iff_removeListAt (state : State) (address : Address) (needle : Lists.Value)
    (out : Outcome Lists.Value) :
    ListRemoves state address needle out ↔ removeListAt address needle state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.listRemoves_iff_removeListAt state address needle out

/-- Index agrees on bound validation, first match and exact read-only state. -/
theorem listIndexes_iff_indexListAt (state : State) (address : Address) (needle : Lists.Value)
    (start stop : Option Lists.Value) (out : Outcome Lists.Value) :
    ListIndexes state address needle start stop out ↔ indexListAt address needle start stop state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.listIndexes_iff_indexListAt state address needle start stop out

/-- Prefix and suffix tests agree on window validation, tuple short-circuit
and the full state reached before the method. -/
theorem stringAffixes_iff_stringAffixAt (state : State) (kind : StringAffix) (receiver : String)
    (pattern : Lists.Value) (start stop : Option Lists.Value) (out : Outcome Lists.Value) :
    StringAffixes state kind receiver pattern start stop out ↔ stringAffixAt kind receiver pattern start stop state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringAffixes_iff_stringAffixAt state kind receiver pattern start stop out

/-- Search selects the extremal whole-byte occurrence, including overlaps. -/
theorem byteSearches_iff_byteSearch (reverse : Bool) (window needle : ByteArray) (out : Option Nat) :
    ByteSearches reverse window needle out ↔ byteSearch reverse window needle = out :=
  Proofs.Languages.Starlark.Functions.Builtins.byteSearches_iff_byteSearch reverse window needle out

/-- Count agrees with ordered nonoverlapping matches and UTF-8 rune progression. -/
theorem byteCounts_iff_byteCount (window needle : ByteArray) (out : Nat) :
    ByteCounts window needle out ↔ byteCount window needle = out :=
  Proofs.Languages.Starlark.Functions.Builtins.byteCounts_iff_byteCount window needle out

/-- Search agrees on validation order, match or miss, and the exact reached state. -/
theorem stringSearches_iff_stringSearchAt (state : State) (kind : StringSearch) (receiver : String)
    (needle : Lists.Value) (start stop : Option Lists.Value) (out : Outcome Lists.Value) :
    StringSearches state kind receiver needle start stop out ↔ stringSearchAt kind receiver needle start stop state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringSearches_iff_stringSearchAt state kind receiver needle start stop out

/-- A nonempty well-formed separator can occur only between UTF-8 boundaries. -/
theorem partitionMatch_boundaries {receiver separator : String} {offset : Nat}
    (nonempty : separator ≠ "") (found : ByteOccurrence receiver.toUTF8 separator.toUTF8 offset) :
    (String.Pos.Raw.mk offset).IsValid receiver ∧
      (String.Pos.Raw.mk (offset + separator.toUTF8.size)).IsValid receiver :=
  Proofs.Languages.Starlark.Functions.Builtins.partitionMatch_boundaries nonempty found

/-- Partition agrees on the ordered fields, fresh cached tuple, or error in the reached state. -/
theorem stringPartitions_iff_stringPartitionAt (state : State) (kind : StringPartition)
    (receiver : String) (separator : Lists.Value) (out : Outcome Lists.Value) :
    StringPartitions state kind receiver separator out ↔
      stringPartitionAt kind receiver separator state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringPartitions_iff_stringPartitionAt state kind receiver separator out

/-- A nonempty anchored match leaves a valid UTF-8 remainder. -/
theorem affixRemainder_valid {kind : StringAffix} {receiver affix : String}
    (nonempty : affix ≠ "")
    (matched : AffixTests kind receiver.toUTF8.data.toList affix.toUTF8.data.toList true) :
    (affixRemainder kind receiver.toUTF8 affix.toUTF8.size).IsValidUTF8 :=
  Proofs.Languages.Starlark.Functions.Builtins.affixRemainder_valid nonempty matched

/-- Affix removal agrees on the returned string or error and full reached state. -/
theorem stringAffixRemovals_iff_stringRemoveAffixAt (state : State) (kind : StringAffix)
    (receiver : String) (affix : Lists.Value) (out : Outcome Lists.Value) :
    StringAffixRemovals state kind receiver affix out ↔
      stringRemoveAffixAt kind receiver affix state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringAffixRemovals_iff_stringRemoveAffixAt state kind receiver affix out

/-- Replacement agrees on ordered matches, bounded output, errors and the full reached state. -/
theorem stringReplaces_iff_stringReplaceAt (state : State) (receiver : String) (old new : Lists.Value)
    (count : Option Lists.Value) (out : Outcome Lists.Value) :
    StringReplaces state receiver old new count out ↔ stringReplaceAt receiver old new count state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringReplaces_iff_stringReplaceAt state receiver old new count out

/-- Splitting agrees on field order, validation, fresh list allocation and reached state. -/
theorem stringSplits_iff_stringSplitAt (state : State) (kind : StringSplit) (receiver : String)
    (sep count : Option Lists.Value) (out : Outcome Lists.Value) :
    StringSplits state kind receiver sep count out ↔ stringSplitAt kind receiver sep count state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringSplits_iff_stringSplitAt state kind receiver sep count out

/-- Byte assembly preserves fragment order and inserts exactly one separator
between successive fragments. -/
theorem joinedBytes_toList (separator : Array UInt8) (pieces : List (Array UInt8)) :
    (joinedBytes separator pieces).toList = separator.toList.intercalate (pieces.map Array.toList) :=
  Proofs.Languages.Starlark.Functions.Builtins.joinedBytes_toList separator pieces

/-- Join agrees on ordered yields, the first reached error and the complete store. -/
theorem stringJoins_iff_stringJoinAt (state : State) (separator : Array UInt8) (source : Lists.Value)
    (out : Outcome Lists.Value) :
    StringJoins state separator source out ↔ stringJoinAt separator source state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringJoins_iff_stringJoinAt state separator source out

/-- Every exit retains the dispatch store, including all preexisting iterator guards. -/
theorem stringJoinAt_finishState (separator : Array UInt8) (source : Lists.Value) (state : State) :
    Lists.Iteration.finishState (stringJoinAt separator source state) = state :=
  Proofs.Languages.Starlark.Functions.Builtins.stringJoinAt_finishState separator source state

/-- The Unicode whitespace test agrees on the Boolean result and complete dispatch state. -/
theorem stringSpaceTests_iff_stringIsSpace (state : State) (text : String) (out : Outcome Lists.Value) :
    StringSpaceTests state text out ↔ .ok (boolValue (stringIsSpace text)) state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringSpaceTests_iff_stringIsSpace state text out

/-- The scalar classifier agrees with membership in the pinned ranges. -/
theorem scalarHasCharacterClass_iff (kind : StringCharacterClass) (c : Char) :
    scalarHasCharacterClass kind c = true ↔ HasCharacterClass kind c :=
  Proofs.Languages.Starlark.Functions.Builtins.scalarHasCharacterClass_iff kind c

/-- The ordered classification rules determine the Boolean and the complete dispatch state. -/
theorem stringCharacterTests_iff_stringHasCharacterClass (kind : StringCharacterClass)
    (state : State) (text : String) (out : Outcome Lists.Value) :
    StringCharacterTests kind state text out ↔ .ok (boolValue (stringHasCharacterClass kind text)) state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringCharacterTests_iff_stringHasCharacterClass kind state text out

/-- The casing observations come from the unique reached interval or the zero default. -/
theorem caseScalarMask_eq_iff (c : Char) (mask : UInt8) :
    caseScalarMask c = mask ↔ ReadsCaseMask c mask :=
  Proofs.Languages.Starlark.Functions.Builtins.caseScalarMask_eq_iff c mask

/-- The independent case scans determine the Boolean and the complete dispatch state. -/
theorem stringCaseTests_iff_stringCasePredicate (kind : StringCasePredicate) (state : State)
    (text : String) (out : Outcome Lists.Value) : StringCaseTests state text kind out ↔
      .ok (boolValue (stringCasePredicate kind text)) state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringCaseTests_iff_stringCasePredicate kind state text out

/-- The reached interval gives the exact scalar target, with identity as the default. -/
theorem mapsSimpleCase_iff_mapSimpleCase (mapping : SimpleCaseMapping) (c emitted : Char) :
    MapsSimpleCase mapping c emitted ↔ mapSimpleCase mapping c = emitted :=
  Proofs.Languages.Starlark.Functions.Builtins.mapsSimpleCase_iff_mapSimpleCase mapping c emitted

/-- The conversion rules agree on the bounded UTF-8 result or error and the full dispatch state. -/
theorem stringCaseConversions_iff_stringCaseConversionAt (state : State) (kind : StringCaseConversion)
    (text : String) (out : Outcome Lists.Value) :
    StringCaseConversions state kind text out ↔ stringCaseConversionAt kind text state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringCaseConversions_iff_stringCaseConversionAt state kind text out

/-- Line splitting agrees on exact UTF-8 fields, errors and the reached store. -/
theorem stringSplitLines_iff_stringSplitLinesAt (state : State) (text : String)
    (keepEnds : Option Lists.Value) (out : Outcome Lists.Value) :
    StringSplitLines state text keepEnds out ↔ stringSplitLinesAt text keepEnds state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringSplitLines_iff_stringSplitLinesAt state text keepEnds out

/-- Stripping agrees on the retained scalars, errors and entire reached state. -/
theorem stringStrips_iff_stringStripAt (state : State) (kind : StringStrip) (receiver : String)
    (cutset : Option Lists.Value) (out : Outcome Lists.Value) :
    StringStrips state kind receiver cutset out ↔ stringStripAt kind receiver cutset state = out :=
  Proofs.Languages.Starlark.Functions.Builtins.stringStrips_iff_stringStripAt state kind receiver cutset out

/-- The built-in rules account for the exact value or error and final store. -/
theorem invokes_iff_invoke (state : State) (id : Builtin) (args : Actual) (out : Outcome Lists.Value) :
    Invokes state id args out ↔ invoke id args state = out :=
  ⟨Proofs.Languages.Starlark.Functions.Builtins.invoke_eq_of_invokes,
    fun h => h ▸ Proofs.Languages.Starlark.Functions.Builtins.invokes_invoke state id args⟩

/-- The admitted binary call returns the unsigned residue and the entire
state reached after argument evaluation and expansion. -/
theorem invokesBinaryHash_iff (state : State) (payload : Array UInt8) (out : Outcome Lists.Value) :
    Invokes state .hash ⟨[.bytes payload], []⟩ out ↔
      out = .ok (.scalar (.int (Int.ofNat (Fnv32.residue payload.toList)))) state := by
  rw [invokes_iff_invoke]
  change (.ok (.scalar (.int (binaryHash payload))) state : Outcome Lists.Value) = out ↔ _
  rw [binaryHash_unsigned, eq_comm]

/-- No constructor error changes the state reached after argument evaluation and
expansion. In particular neither a rejected call nor a failed member prefix
allocates a set cell. -/
theorem invoke_set_error_preserves {state final : State} {args : Actual} {error : Error}
    (ran : invoke .set args state = .error error final) : final = state :=
  Proofs.Languages.Starlark.Functions.Builtins.set_error_preserves ((invokes_iff_invoke ..).mpr ran)

end Silmaril.Languages.Starlark.Functions.Builtins
