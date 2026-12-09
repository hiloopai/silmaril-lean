module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Reads
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Coherence
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Frame

public section

open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)

namespace Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

/-- An accepted read supplies the canonical cached code. -/
theorem observe_canonical {seed : Option Seed} (heap : Heap) (depth : Nat) (key : Value) (out : RawObservation)
    (seen : observeAt heap depth key seed = some out) :
    ({ heap := heap } : State).keyOf key = .ok out.code :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.observe_canonical heap depth key out seen

/-- Canonical codes for text distinguish exactly the byte sequences of Go strings. -/
theorem text_codes_eq_iff (left right : String) :
    ([.string left] : Key) = [.string right] ↔ left.toUTF8 = right.toUTF8 := by
  rw [TextHash.utf8_eq_iff]
  simp

/-- The observed raw hash feeds its parent before zero reservation. -/
theorem observe_hash {seed : Option Seed} (heap : Heap) (depth fuel : Nat) (enough : depth ≤ fuel) (key : Value)
    (out : RawObservation) (seen : observeAt heap depth key seed = some out) :
    hashAt heap fuel key seed = .ok out.word :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.observe_hash heap depth fuel enough key out seen

/-- Accepted keys compare totally at the stated budget, and equal codes give equal raw hashes. -/
theorem compare_observed {seed : Option Seed} (heap : Heap) (depth fuel : Nat) (enough : depth ≤ fuel)
    (left right : Value) (a b : RawObservation)
    (readLeft : observeAt heap depth left seed = some a) (readRight : observeAt heap depth right seed = some b) :
    Lists.Comparison.equalAt heap fuel left right = .ok (a.code == b.code) ∧
      (a.code = b.code → a.word = b.word) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.compare_observed heap depth fuel enough left right a b readLeft readRight

theorem stable_refl (heap : Heap) : StableReads heap heap :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.stable_refl heap

/-- Appending to the heap preserves reads of existing tuple keys. -/
theorem stable_append (heap newer : Heap) : StableReads heap (heap ++ newer) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.stable_append heap newer

/-- Editing an existing dictionary cell preserves tuple reads and caches. -/
theorem stable_dictionary_edit (heap : Heap) (address : Lists.Address) (before after : List Entry)
    (oldFrozen newFrozen : Bool) (cell : heap[address]? = some ⟨.dict before, oldFrozen⟩) :
    StableReads heap (heap.setIfInBounds address ⟨.dict after, newFrozen⟩) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.stable_dictionary_edit heap address before after oldFrozen newFrozen cell

/-- A snapshot profile is coherent in any heap preserving its tuple reads and size bound. -/
theorem coherent_of_stable {seed : Option Seed} (before after : Heap) (stable : StableReads before after) :
    Coherent after (profileWith before seed) seed :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.coherent_of_stable before after stable

/-- A new snapshot retains the earlier observations. -/
theorem profile_retains {seed : Option Seed} (before after : Heap) (stable : StableReads before after)
    (key : Value) (out : Abstraction.KeyObservation)
    (admitted : profileWith before seed key = some out) : profileWith after seed key = some out :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.profile_retains before after stable key out admitted

/-- A dictionary-only edit preserves the entire profile. -/
theorem profile_dictionary_edit {seed : Option Seed} (heap : Heap) (address : Lists.Address) (before after : List Entry)
    (oldFrozen newFrozen : Bool) (cell : heap[address]? = some ⟨.dict before, oldFrozen⟩) :
    profileWith (heap.setIfInBounds address ⟨.dict after, newFrozen⟩) seed = profileWith heap seed :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.profile_dictionary_edit heap address before after oldFrozen newFrozen cell

/-- The ordered table relation survives stable heap growth. -/
theorem related_stable {seed : Option Seed} (before after : Heap) (stable : StableReads before after)
    (table : Deletion.Table) (entries : List Entry)
    (related : Abstraction.Related before (profileWith before seed) table entries seed) :
    Abstraction.Related after (profileWith after seed) table entries seed :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.related_stable before after stable table entries related

/-- Guarded assignment preserves the tuple relation on insertion, replacement and rejection. -/
theorem writeDict_lockstep {seed : Option Seed} (state : State) (address : Lists.Address) (table : Guards.Table)
    (entries : List Entry) (key value : Value) (query : Abstraction.KeyObservation)
    (related : Guards.RelatedWith (profileWith state.heap seed) state address table entries seed)
    (admitted : profileWith state.heap seed key = some query) :
    Guards.AssignsTogetherWith (profileWith state.heap seed) state address table entries seed
      (Guards.set state.heap table key value seed) (writeDict address key value state) :=
  Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.writeDict_lockstep state address table entries key value query related admitted

/-- Pin-matched lookup returns the same stored entry as canonical selection. -/
theorem lookup_agrees {seed : Option Seed} (heap : Heap) (table : Deletion.Table) (entries : List Entry)
    (key : Value) (query : KeyObservation) (related : Abstraction.Related heap (profileWith heap seed) table entries seed)
    (admitted : profileWith heap seed key = some query) :
    lookupEntry heap (profileWith heap seed) table key seed = .ok (findEntry query.code entries) :=
  Abstraction.lookup_agrees heap _ table entries key query (coherent_of_stable heap heap (stable_refl heap)) related admitted

/-- Live canonical reads use the same entry and retain the canonical read state. -/
theorem readDict_agrees {seed : Option Seed} (state : State) (address : Lists.Address)
    (table : Deletion.Table) (entries : List Entry) (key : Value) (query : KeyObservation)
    (related : Abstraction.Related state.heap (profileWith state.heap seed) table entries seed)
    (admitted : profileWith state.heap seed key = some query) (frozen : Bool)
    (cell : state.heap[address]? = some ⟨.dict entries, frozen⟩) :
    ∃ found, lookupEntry state.heap (profileWith state.heap seed) table key seed = .ok found ∧
      Comparison.lookupDictionary state.heap address key = .ok found ∧
      readDict address key state = (match found with
        | some entry => .ok entry.value state
        | none => .error (.missingKey key) state) :=
  Abstraction.readDict_agrees state address _ table entries key query
    (coherent_of_stable _ _ (stable_refl _)) related admitted frozen cell

end Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
