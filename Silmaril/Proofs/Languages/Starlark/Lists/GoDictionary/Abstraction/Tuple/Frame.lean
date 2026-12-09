module

public import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Defs
public import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Defs
import Silmaril.Languages.Starlark.Lists.GoDictionary.Guards.Thms
import Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Thms
import Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple.Coherence

public section

open Silmaril.Languages.Starlark.Lists.GoDictionary.TextHash (Seed)

namespace Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Lists (Heap Entry State writeDict)
open Silmaril.Languages.Starlark.Lists
open Silmaril.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple

theorem stable_refl (heap : Heap) : StableReads heap heap :=
  ⟨Nat.le_refl _, fun _ _ _ frozen read => ⟨frozen, read⟩⟩

theorem stable_append (heap newer : Heap) : StableReads heap (heap ++ newer) := by
  refine ⟨by simp, ?_⟩
  intro address fields cache frozen read
  obtain ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp read
  exact ⟨frozen, (Array.getElem?_append_left bound).trans read⟩

theorem stable_dictionary_edit (heap : Heap) (address : Lists.Address) (before after : List Entry)
    (oldFrozen newFrozen : Bool) (cell : heap[address]? = some ⟨.dict before, oldFrozen⟩) :
    StableReads heap (heap.setIfInBounds address ⟨.dict after, newFrozen⟩) := by
  refine ⟨by simp, ?_⟩
  intro other fields cache frozen read
  have separate : address ≠ other := by
    intro same
    subst other
    simp [cell] at read
  exact ⟨frozen, (Array.getElem?_setIfInBounds_ne separate).trans read⟩

theorem profile_dictionary_edit {seed : Option Seed} (heap : Heap) (address : Lists.Address) (before after : List Entry)
    (oldFrozen newFrozen : Bool) (cell : heap[address]? = some ⟨.dict before, oldFrozen⟩) :
    profileWith (heap.setIfInBounds address ⟨.dict after, newFrozen⟩) seed = profileWith heap seed := by
  let updated := heap.setIfInBounds address ⟨.dict after, newFrozen⟩
  have forward := stable_dictionary_edit heap address before after oldFrozen newFrozen cell
  have backward : StableReads updated heap := by
    refine ⟨by simp [updated], ?_⟩
    intro other fields cache frozen read
    have separate : address ≠ other := by
      intro same
      subst other
      have bound := (Array.getElem?_eq_some_iff.mp cell).choose
      have newCell : updated[address]? = some ⟨.dict after, newFrozen⟩ :=
        Array.getElem?_setIfInBounds_self_of_lt bound
      simp [newCell] at read
    exact ⟨frozen, (Array.getElem?_setIfInBounds_ne separate).symm.trans read⟩
  funext key
  cases admitted : profileWith heap seed key with
  | some obs => exact profile_retains heap updated forward key obs admitted
  | none =>
    cases read : profileWith updated seed key with
    | none => rfl
    | some obs =>
      have previous := profile_retains updated heap backward key obs read
      rw [admitted] at previous
      cases previous

private theorem observe_cell_retained {seed : Option Seed} (before after : Heap) (stable : StableReads before after)
    (table : GoDictionary.Deletion.Table) (address : GoDictionary.Deletion.Address) (entry : Entry)
    (seen : GoDictionary.Abstraction.observeCell (profileWith before seed) table address = some entry) :
    GoDictionary.Abstraction.observeCell (profileWith after seed) table address = some entry := by
  cases read : table.cells address with
  | none => simp [GoDictionary.Abstraction.observeCell, read] at seen
  | some row =>
    cases admitted : profileWith before seed row.key with
    | none => simp [GoDictionary.Abstraction.observeCell, read, GoDictionary.Abstraction.observeRow, admitted] at seen
    | some obs =>
      have same := profile_retains before after stable row.key obs admitted
      simpa [GoDictionary.Abstraction.observeCell, read, GoDictionary.Abstraction.observeRow, admitted, same] using seen

theorem related_stable {seed : Option Seed} (before after : Heap) (stable : StableReads before after)
    (table : GoDictionary.Deletion.Table) (entries : List Entry)
    (related : GoDictionary.Abstraction.Related before (profileWith before seed) table entries seed) :
    GoDictionary.Abstraction.Related after (profileWith after seed) table entries seed := by
  have framed := GoDictionary.Abstraction.related_heap before after (profileWith before seed) table entries
    (coherent_of_stable before before (stable_refl _)) (coherent_of_stable before after stable) related
  refine ⟨framed.layout, framed.replay, ?_, framed.unique⟩
  rw [← related.ordered]
  apply List.map_congr_left
  intro address mem
  have observed := List.mem_map_of_mem (f := GoDictionary.Abstraction.observeCell (profileWith before seed) table) mem
  rw [related.ordered] at observed
  obtain ⟨entry, _, eq⟩ := List.mem_map.mp observed
  rw [← eq]
  exact observe_cell_retained before after stable table address entry eq.symm

theorem writeDict_lockstep {seed : Option Seed} (state : State) (address : Lists.Address) (table : GoDictionary.Guards.Table)
    (entries : List Entry) (key value : Lists.Value) (query : GoDictionary.Abstraction.KeyObservation)
    (related : GoDictionary.Guards.RelatedWith (profileWith state.heap seed) state address table entries seed)
    (admitted : profileWith state.heap seed key = some query) :
    GoDictionary.Guards.AssignsTogetherWith (profileWith state.heap seed) state address table entries seed
      (GoDictionary.Guards.set state.heap table key value seed) (writeDict address key value state) := by
  refine GoDictionary.Guards.writeDict_admitted state address table entries key value _ query related admitted
    (coherent_of_stable _ _ (stable_refl _)) ?_
  intro rows _
  exact coherent_of_stable _ _
    (stable_dictionary_edit state.heap address entries rows table.frozen false related.cell)

end Silmaril.Proofs.Languages.Starlark.Lists.GoDictionary.Abstraction.Tuple
