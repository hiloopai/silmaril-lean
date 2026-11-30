module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Replacement.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Replacement.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem fields_initial (ready : Many.Internal.Bindings) :
    (initialSlots ready).map Slot.field = ready.map Prod.fst := by
  simp [initialSlots, List.map_map, Function.comp_def]

private theorem fields_update (id : Int) (update : Update) (values : DictionaryValues) (active : List Slot) :
    (updateSlots id update values active).map Slot.field = active.map Slot.field := by
  induction active with
  | nil => rfl
  | cons slot rest ih => by_cases equal : id = slot.field.id <;> simp [updateSlots, equal, ih]

private theorem binding_shape (active : List Slot) :
    (bindings active).map Prod.fst = active.map Slot.field := by
  simp [bindings, List.map_map, Function.comp_def]

private def StepWire (limits : Stream.Limits) (input : KBytes) (fields : List Dictionary.Field)
    (advertised : Bool) (highest : Nat) (before : Cursor) : Step before → Prop
  | .refused _ => True
  | .marker => EnvelopeWire limits.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire limits input fields advertised highest before event after

private theorem update_step_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {before : Cursor} {advertised : Bool} {highest size : Nat}
    {message : BatchMessage} {id : Int} {delta : Bool} (wf : input.wf = true)
    (frame : MessageWire limits input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire limits input fields advertised highest before
      (updateStep limits input advertised highest before size message id delta) := by
  unfold updateStep
  split
  · trivial
  · rename_i slot found
    split
    · trivial
    · rename_i feature
      split
      · trivial
      · rename_i generation
        split
        · trivial
        · rename_i work
          split
          · trivial
          · rename_i more count
            dsimp only
            split
            · trivial
            · rename_i values accepted
              exact .dictionary frame kind found (by intro noDelta; simpa [featureRequired, noDelta] using feature)
                (by intro noDelta; exact Nat.lt_of_not_ge (by simpa [generationExhausted, noDelta] using generation))
                count (Nat.le_of_not_gt work) (Stream.Replacement.Internal.values_wire wf accepted)

private theorem record_step_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {before : Cursor} {advertised : Bool} {highest size : Nat}
    {message : BatchMessage} (wf : input.wf = true)
    (matched : Many.BindingsMatch (Many.Delta.Internal.snapshot (bindings before.active)) fields
      (bindings before.active))
    (frame : MessageWire limits input before.wire.offset size message) (kind : message.kind = .record) :
    StepWire limits input fields advertised highest before (recordStep limits input fields before size message) := by
  unfold recordStep
  split
  · trivial
  · rename_i preparation
    split
    · trivial
    · rename_i more count
      split
      · trivial
      · trivial
      · rename_i accepted decoded
        obtain ⟨_, same, original⟩ := Many.Internal.record_body_wire wf matched
          (cursor := recordCursor limits before) frame kind decoded
        cases same
        exact .record count (Nat.le_of_not_gt preparation) original

private theorem step_wire {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {before : Cursor} {advertised : Bool} {highest : Nat} (wf : input.wf = true)
    (matched : Many.BindingsMatch (Many.Delta.Internal.snapshot (bindings before.active)) fields
      (bindings before.active)) :
    StepWire limits input fields advertised highest before (step limits input fields advertised highest before) := by
  unfold step
  split
  · trivial
  split
  · trivial
  · rename_i opened
    exact Many.Internal.eos_wire wf opened
  · rename_i size message opened
    have source := Stream.Internal.next_wire wf opened
    split
    · rename_i kind
      exact update_step_wire wf source kind
    · rename_i kind
      exact record_step_wire wf matched source kind

private theorem event_shape {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {before after : Cursor} {advertised : Bool} {highest : Nat} {event : Event}
    (wire : EventWire limits input fields advertised highest before event after) :
    after.active.map Slot.field = before.active.map Slot.field := by
  cases wire with
  | record => rfl
  | dictionary => apply fields_update

private theorem tail_wire_aux {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {advertised : Bool} {highest : Nat}
    (wf : input.wf = true) (distinct : (fields.map (·.id)).Nodup)
    (before : Cursor) (shape : before.active.map Slot.field = fields) (reversed : List Event) :
    let result := readTail limits input fields advertised highest before reversed
    ∃ events, result.1 = reversed.reverse ++ events ∧
      TailWire limits input fields advertised highest before events result.2 := by
  dsimp only
  rw [readTail]
  have wire := step_wire (limits := limits) (before := before) (advertised := advertised) (highest := highest)
    wf (Many.Delta.Internal.snapshot_matches ((binding_shape before.active).trans shape) distinct)
  cases stepped : step limits input fields advertised highest before with
  | refused cause => exact ⟨[], by simp, .refused stepped⟩
  | marker =>
    rw [stepped] at wire
    exact ⟨[], by simp, .marker wire⟩
  | next event after smaller =>
    rw [stepped] at wire
    obtain ⟨events, order, rest⟩ := tail_wire_aux wf distinct after
      ((event_shape wire).trans shape) (event :: reversed)
    exact ⟨event :: events, by simpa [List.append_assoc] using order, .next wire rest⟩
termination_by before.fuel

private theorem after_bases_wire {limits : Many.Replacement.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {advertised : Bool} {pass : Many.Internal.BasePass}
    (wf : input.wf = true) (distinct : (fields.map (·.id)).Nodup) :
    let result := afterBases limits input fields advertised pass
    AfterBasesWire limits input fields advertised pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : Many.Internal.prepare fields pass.seen.reverse pass.cursor (entriesUsed limits pass) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨binding, cursor⟩ := result
      have matched := Many.Internal.prepare_wire ready
      have shape := (fields_initial binding).trans (Many.Delta.Internal.binding_fields matched)
      obtain ⟨events, order, tail⟩ := tail_wire_aux (limits := Many.Internal.forWidth limits.many fields.length)
        (advertised := advertised) (highest := limits.generations) wf distinct
        (initialCursor limits pass binding cursor) shape []
      simpa [order] using And.intro matched tail

theorem read_wire {limits : Many.Replacement.Limits} {input : KBytes} {trace : Many.Replacement.Trace}
    (success : Many.Replacement.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Many.Replacement.read at success
  obtain ⟨⟨advertised, fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  unfold openSchema at opened
  split at opened
  · contradiction
  obtain ⟨⟨size, flag, parsed⟩, original, opened⟩ := bind_ok opened
  dsimp only at opened
  split at opened
  · contradiction
  rename_i work
  split at opened
  · rename_i distinct
    cases opened
    obtain ⟨budget, wf, envelope, bytes, schema⟩ := Stream.Internal.openWith_wire (mapError_ok original)
    exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, Nat.le_of_not_gt work,
      Many.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf distinct⟩
  · contradiction

private def Matches (snapshot : Dictionaries) : List Dictionary.Field → List Slot → Prop
  | [], [] => True
  | field :: fields, slot :: slots =>
    slot.field = field ∧ snapshot field.id = some (slot.generation, slot.values.toList) ∧
      Matches snapshot fields slots
  | _, _ => False

private theorem match_fields {snapshot : Dictionaries} {fields : List Dictionary.Field} {active : List Slot}
    (matched : Matches snapshot fields active) : active.map Slot.field = fields := by
  induction fields generalizing active with
  | nil => cases active <;> simp_all [Matches]
  | cons field fields ih =>
    cases active with
    | nil => contradiction
    | cons slot slots => simp [matched.1, ih matched.2.2]

private theorem match_initial {bases : Many.Bases} {fields : List Dictionary.Field} {ready : Many.Internal.Bindings}
    (matched : Many.BindingsMatch bases fields ready) : Matches (baseSnapshot bases) fields (initialSlots ready) := by
  induction fields generalizing ready with
  | nil => cases ready <;> simp_all [Many.BindingsMatch, initialSlots, Matches]
  | cons field fields ih =>
    cases ready with
    | nil => contradiction
    | cons pair ready =>
      obtain ⟨bound, values⟩ := pair
      exact ⟨matched.1, by simp [baseSnapshot, matched.2.1], ih matched.2.2⟩

private theorem match_congr {snapshot other : Dictionaries} {fields : List Dictionary.Field}
    {active : List Slot} (matched : Matches snapshot fields active)
    (same : ∀ field ∈ fields, other field.id = snapshot field.id) : Matches other fields active := by
  induction fields generalizing active with
  | nil => cases active <;> simp_all [Matches]
  | cons field fields ih =>
    cases active with
    | nil => contradiction
    | cons slot slots =>
      exact ⟨matched.1, (same field (by simp)).trans matched.2.1,
        ih matched.2.2 (fun other member => same other (List.mem_cons_of_mem _ member))⟩

theorem update_other {snapshot : Dictionaries} {id query : Int} (different : query ≠ id)
    (update : Update) (entries : DictionaryValues) :
    updateAt snapshot id update entries query = snapshot query := by
  simp [updateAt, different]

private theorem match_update {snapshot : Dictionaries} {fields : List Dictionary.Field}
    {active : List Slot} (matched : Matches snapshot fields active) (distinct : (fields.map (·.id)).Nodup)
    (id : Int) (update : Update) (entries : DictionaryValues) :
    Matches (updateAt snapshot id update entries) fields (updateSlots id update entries active) := by
  induction fields generalizing active with
  | nil => cases active <;> simp_all [Matches, updateSlots]
  | cons field fields ih =>
    cases active with
    | nil => contradiction
    | cons slot rest =>
      obtain ⟨slotField, found, tail⟩ := matched
      obtain ⟨fresh, later⟩ := List.nodup_cons.mp distinct
      by_cases named : id = field.id
      · subst id
        simp only [updateSlots, slotField, ↓reduceIte, Matches]
        refine ⟨trivial, by simp [updateAt, found, Stream.Replacement.Update.apply_toList], ?_⟩
        apply match_congr tail
        intro other member
        apply update_other _ update entries
        intro same
        exact fresh (List.mem_map.mpr ⟨other, member, same⟩)
      · simp only [updateSlots, slotField, named, ↓reduceIte, Matches]
        exact ⟨trivial, (update_other (Ne.symm named) update entries).trans found, ih tail later⟩

private theorem match_active {snapshot : Dictionaries} {fields : List Dictionary.Field}
    {active : List Slot} {id : Int} {slot : Slot} (matched : Matches snapshot fields active)
    (found : lookup id active = some slot) : (snapshot id).isSome := by
  induction fields generalizing active with
  | nil => cases active <;> contradiction
  | cons field fields ih =>
    cases active with
    | nil => contradiction
    | cons first rest =>
      obtain ⟨slotField, current, tail⟩ := matched
      by_cases named : id = field.id
      · simp [named, current]
      · exact ih tail (by simpa [lookup, slotField, named] using found)

private theorem record_at {snapshot : Dictionaries} {bases : Many.Bases}
    {fields : List Dictionary.Field} {active : List Slot} {columns : List Column} {batch : Many.Batch}
    (observed : Many.ExpandedById bases fields columns batch) (matched : Matches snapshot fields active)
    (lookup : Many.BindingsMatch bases fields (bindings active)) :
    RecordAt snapshot fields (generations active) batch := by
  induction fields generalizing active columns batch with
  | nil =>
    cases active <;> cases batch <;> cases columns <;>
      simp_all [Matches, Many.ExpandedById, RecordAt, generations]
  | cons field fields ih =>
    cases active with
    | nil => contradiction
    | cons slot active =>
      cases columns with
      | nil => contradiction
      | cons column columns =>
        cases batch with
        | nil => contradiction
        | cons first rest =>
          obtain ⟨_, current, later⟩ := matched
          obtain ⟨values, found, _, expanded, remaining⟩ := observed
          have same := Option.some.inj (found.symm.trans lookup.2.1)
          subst values
          exact ⟨_, current, expanded, ih remaining later lookup.2.2⟩

private theorem tail_reference {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {before : Cursor} {advertised : Bool} {highest : Nat} {events : List Event} {stop : Many.Replacement.Termination}
    (wire : TailWire limits input fields advertised highest before events stop)
    (distinct : (fields.map (·.id)).Nodup) {snapshot : Dictionaries}
    (matched : Matches snapshot fields before.active) :
    ReferencePrefix fields snapshot events := by
  induction wire generalizing snapshot with
  | refused => trivial
  | marker => trivial
  | next event _ ih =>
    cases event with
    | record _ _ original =>
      obtain ⟨_, _, _, _, record, _⟩ := original.frame
      obtain ⟨_, _, _, _, _, _, observed⟩ := record
      have shape := (binding_shape _).trans (match_fields matched)
      exact ⟨record_at observed matched (Many.Delta.Internal.snapshot_matches shape distinct), ih matched⟩
    | dictionary _ _ found _ _ _ _ _ =>
      exact ⟨match_active matched found, ih (match_update matched distinct _ _ _)⟩

theorem trace_reference {limits : Many.Replacement.Limits} {input : KBytes} {trace : Many.Replacement.Trace}
    (wire : TraceWire limits input trace) : ReferencePrefix trace.fields (baseSnapshot trace.bases) trace.events := by
  obtain ⟨_, pass, _, _, _, _, _, bases, tail⟩ := wire.schema
  unfold AfterBasesWire at tail
  split at tail
  · simp [tail.1, ReferencePrefix]
  · split at tail
    · simp [tail.1, ReferencePrefix]
    · obtain ⟨matched, rest⟩ := tail
      rw [bases]
      exact tail_reference rest wire.distinct (match_initial matched)

theorem record_snapshot {fields : List Dictionary.Field} {snapshot : Dictionaries}
    {earlier later : List Event} {generations : List Nat} {batch : Many.Batch}
    (observed : ReferencePrefix fields snapshot (earlier ++ .record generations batch :: later)) :
    RecordAt (replay snapshot earlier) fields generations batch := by
  induction earlier generalizing snapshot with
  | nil => exact observed.1
  | cons event earlier ih => cases event <;> exact ih observed.2

private theorem record_deterministic {fields : List Dictionary.Field} {snapshot : Dictionaries}
    {firstGen laterGen : List Nat} {first later : Many.Batch}
    (one : RecordAt snapshot fields firstGen first) (two : RecordAt snapshot fields laterGen later)
    (same : first.map (·.indices) = later.map (·.indices)) :
    firstGen = laterGen ∧ first = later := by
  induction fields generalizing firstGen laterGen first later with
  | nil =>
    cases firstGen <;> cases laterGen <;> cases first <;> cases later <;> simp_all [RecordAt]
  | cons field fields ih =>
    cases firstGen with
    | nil => contradiction
    | cons gen gens =>
      cases laterGen with
      | nil => contradiction
      | cons gen' gens' =>
        cases first with
        | nil => contradiction
        | cons first earlier =>
          cases later with
          | nil => contradiction
          | cons later remaining =>
            obtain ⟨values, found, earlierValue, earlierTail⟩ := one
            obtain ⟨values', found', laterValue, laterTail⟩ := two
            have key := Option.some.inj (found.symm.trans found')
            cases key
            have ⟨indices, tails⟩ := List.cons.inj same
            change first.indices = later.indices at indices
            rw [← indices] at laterValue
            have valuesEqual := Option.some.inj (earlierValue.symm.trans laterValue)
            obtain ⟨rfl, rfl⟩ := ih earlierTail laterTail tails
            cases first
            cases later
            cases indices
            cases valuesEqual
            exact ⟨rfl, rfl⟩

theorem record_stable {fields : List Dictionary.Field} {snapshot : Dictionaries}
    {earlier suffix extended : List Event} {firstGen laterGen : List Nat} {first later : Many.Batch}
    (one : ReferencePrefix fields snapshot (earlier ++ .record firstGen first :: suffix))
    (two : ReferencePrefix fields snapshot (earlier ++ .record laterGen later :: extended))
    (same : first.map (·.indices) = later.map (·.indices)) :
    firstGen = laterGen ∧ first = later :=
  record_deterministic (record_snapshot one) (record_snapshot two) same

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Replacement
