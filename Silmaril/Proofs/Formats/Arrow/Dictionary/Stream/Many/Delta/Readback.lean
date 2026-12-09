module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Delta.Thms
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many (Bases)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal (Bindings)
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Delta.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

theorem binding_fields {bases : Bases} {fields : List Dictionary.Field} {bindings : Bindings}
    (matched : Many.BindingsMatch bases fields bindings) : bindings.map Prod.fst = fields := by
  induction fields generalizing bindings with
  | nil => cases bindings <;> simp_all [Many.BindingsMatch]
  | cons field fields ih =>
    cases bindings with
    | nil => contradiction
    | cons pair rest =>
      obtain ⟨f, values⟩ := pair
      obtain ⟨rfl, _, tail⟩ := matched
      simp [ih tail]

private theorem matches_agree {first second : Bases} {fields : List Dictionary.Field}
    {bindings : Bindings} (left : Many.BindingsMatch first fields bindings)
    (right : Many.BindingsMatch second fields bindings) :
    ∀ field ∈ fields, first.lookup field.id = second.lookup field.id := by
  induction fields generalizing bindings with
  | nil => simp
  | cons field fields ih =>
    cases bindings with
    | nil => contradiction
    | cons pair rest =>
      obtain ⟨f, values⟩ := pair
      intro query member
      rcases List.mem_cons.mp member with rfl | tail
      · rw [left.2.1, right.2.1]
      · exact ih left.2.2 right.2.2 query tail

private theorem matches_congr {first second : Bases} {fields : List Dictionary.Field}
    {bindings : Bindings} (matched : Many.BindingsMatch first fields bindings)
    (same : ∀ field ∈ fields, first.lookup field.id = second.lookup field.id) :
    Many.BindingsMatch second fields bindings := by
  induction fields generalizing bindings with
  | nil => cases bindings <;> simp_all [Many.BindingsMatch]
  | cons field fields ih =>
    cases bindings with
    | nil => contradiction
    | cons pair rest =>
      obtain ⟨f, values⟩ := pair
      exact ⟨matched.1, (same field (by simp)).symm.trans matched.2.1,
        ih matched.2.2 (fun other member => same other (List.mem_cons_of_mem _ member))⟩

theorem snapshot_matches {fields : List Dictionary.Field} {bindings : Bindings}
    (shape : bindings.map Prod.fst = fields) (distinct : (fields.map (·.id)).Nodup) :
    Many.BindingsMatch (snapshot bindings) fields bindings := by
  induction bindings generalizing fields with
  | nil => cases fields <;> simp_all [Many.BindingsMatch]
  | cons pair bindings ih =>
    obtain ⟨field, values⟩ := pair
    subst fields
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.mp distinct
    have matched := ih rfl (by simpa [List.map_map, Function.comp_def] using nodup)
    refine ⟨rfl, List.lookup_cons_self, matches_congr matched ?_⟩
    intro other member
    have different : other.id ≠ field.id := by
      intro equal
      apply fresh
      have same : field.id ∈ (bindings.map Prod.fst).map (·.id) :=
        List.mem_map.mpr ⟨other, member, equal⟩
      simpa [List.map_map, Function.comp_def] using same
    have compare : (other.id == field.id) = false := by
      cases equal : other.id == field.id
      · rfl
      · exact False.elim (different (beq_iff_eq.mp equal))
    simp [snapshot, List.lookup_cons, compare]

private theorem append_fields (id : Int) (entries : DictionaryValues) (bindings : Bindings) :
    (appendBinding id entries bindings).map Prod.fst = bindings.map Prod.fst := by
  induction bindings with
  | nil => rfl
  | cons pair bindings ih =>
    obtain ⟨field, values⟩ := pair
    by_cases equal : id = field.id <;> simp [appendBinding, equal, ih]

private theorem lookup_snapshot (id : Int) (bindings : Bindings) :
    (lookupBinding id bindings).map Array.toList = (snapshot bindings).lookup id := by
  induction bindings with
  | nil => rfl
  | cons pair bindings ih =>
    obtain ⟨field, values⟩ := pair
    cases compare : id == field.id
    · have different : id ≠ field.id := fun same => by simp [same] at compare
      simp [lookupBinding, snapshot, List.lookup_cons, different, compare, ih]
    · have same := beq_iff_eq.mp compare
      simp [lookupBinding, snapshot, same]

private theorem lookup_declared {id : Int} {bindings : Bindings} {active : Array (Option String)}
    (found : lookupBinding id bindings = some active) :
    ∃ field ∈ bindings.map Prod.fst, field.id = id := by
  induction bindings with
  | nil => contradiction
  | cons pair bindings ih =>
    obtain ⟨field, values⟩ := pair
    by_cases equal : id = field.id
    · exact ⟨field, by simp, equal.symm⟩
    · have tail : lookupBinding id bindings = some active := by simpa [lookupBinding, equal] using found
      obtain ⟨other, member, otherId⟩ := ih tail
      exact ⟨other, List.mem_cons_of_mem _ member, otherId⟩

private theorem lookup_append_binding (bindings : Bindings) (id query : Int) (entries : DictionaryValues) :
    lookupBinding query (appendBinding id entries bindings) =
      if query = id then (lookupBinding id bindings).map (fun cells : Array (Option String) => cells ++ entries)
      else lookupBinding query bindings := by
  induction bindings with
  | nil => by_cases equal : query = id <;> simp [appendBinding, lookupBinding, equal]
  | cons pair bindings ih =>
    obtain ⟨field, values⟩ := pair
    by_cases target : id = field.id
    · by_cases queryEq : query = id
      · subst query
        simp [appendBinding, lookupBinding, target]
      · have other : query ≠ field.id := target ▸ queryEq
        simp [appendBinding, lookupBinding, target, other]
    · by_cases queryEq : query = id
      · subst query
        simp [appendBinding, lookupBinding, target, ih]
      · by_cases head : query = field.id
        · simp [appendBinding, lookupBinding, target, head, Ne.symm target]
        · simp [appendBinding, lookupBinding, target, queryEq, head, ih]

theorem snapshot_append (bindings : Bindings) (id query : Int) (entries : DictionaryValues) :
    (snapshot (appendBinding id entries bindings)).lookup query =
      appendAt (fun key => (snapshot bindings).lookup key) id entries query := by
  simp only [← lookup_snapshot, lookup_append_binding, appendAt]
  split
  · cases lookupBinding id bindings <;> simp
  · rfl

private def StepWire (limits : Stream.Limits) (input : KBytes) (fields : List Dictionary.Field)
    (before : Cursor) : Step before → Prop
  | .refused _ => True
  | .marker => EnvelopeWire limits.ipc input.toList before.wire.offset .eos
  | .next event after _ => EventWire limits input fields before event after

private theorem append_step_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {before : Cursor} {size : Nat} {message : BatchMessage}
    {id : Int} {delta : Bool} (wf : input.wf = true)
    (frame : MessageWire limits input before.wire.offset size message)
    (kind : message.kind = .dictionary id delta) :
    StepWire limits input fields before (appendStep limits input before size message id delta) := by
  unfold appendStep
  split
  · trivial
  · rename_i active found
    cases delta
    · trivial
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      split
      · trivial
      · rename_i budget
        split
        · trivial
        · rename_i more count
          split
          · trivial
          · rename_i values accepted
            exact .append frame kind found count (Nat.le_of_not_gt budget)
              (Stream.Delta.Internal.values_wire wf accepted)

private theorem record_step_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {before : Cursor} {size : Nat} {message : BatchMessage}
    (wf : input.wf = true) (matched : Many.BindingsMatch (snapshot before.bindings) fields before.bindings)
    (frame : MessageWire limits input before.wire.offset size message) (kind : message.kind = .record) :
    StepWire limits input fields before (recordStep limits input fields before size message) := by
  unfold recordStep
  split
  · trivial
  · rename_i more count
    split
    · trivial
    · trivial
    · rename_i accepted decoded
      obtain ⟨_, same, original⟩ := Many.Internal.record_body_wire wf matched frame kind decoded
      cases same
      exact .record count original

private theorem step_wire {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {before : Cursor} (wf : input.wf = true)
    (matched : Many.BindingsMatch (snapshot before.bindings) fields before.bindings) :
    StepWire limits input fields before (step limits input fields before) := by
  unfold step stepWith Stream.Many.Delta.Internal.stepUsing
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
      exact append_step_wire wf source kind
    · rename_i kind
      exact record_step_wire wf matched source kind

private theorem event_shape {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {before after : Cursor} {event : Event} (wire : EventWire limits input fields before event after) :
    after.bindings.map Prod.fst = before.bindings.map Prod.fst := by
  cases wire with
  | record => rfl
  | append => apply append_fields

private theorem tail_wire_aux {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} (wf : input.wf = true) (distinct : (fields.map (·.id)).Nodup)
    (before : Cursor) (shape : before.bindings.map Prod.fst = fields) (reversed : List Event) :
    ∃ events, (readTail limits input fields before reversed).1 = reversed.reverse ++ events ∧
      TailWire limits input fields before events (readTail limits input fields before reversed).2 := by
  rw [readTail, readTailWith]
  have wire := step_wire (limits := limits) (before := before) wf (snapshot_matches shape distinct)
  cases stepped : step limits input fields before with
  | refused cause => exact ⟨[], by simp, .refused stepped⟩
  | marker =>
    rw [stepped] at wire
    exact ⟨[], by simp, .marker wire⟩
  | next event after smaller =>
    rw [stepped] at wire
    obtain ⟨events, order, rest⟩ := tail_wire_aux wf distinct after
      ((event_shape wire).trans shape) (event :: reversed)
    exact ⟨event :: events, by simpa [readTail, List.append_assoc] using order, .next wire rest⟩
termination_by before.fuel

private theorem after_bases_wire {limits : Many.Delta.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {pass : Many.Internal.BasePass}
    (wf : input.wf = true) (distinct : (fields.map (·.id)).Nodup) :
    let result := afterBases limits input fields pass
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [AfterBasesWire, afterBases]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases ready : Many.Internal.prepare fields pass.seen.reverse pass.cursor
        (limits.many.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok result =>
      obtain ⟨bindings, cursor⟩ := result
      have matched := Many.Internal.prepare_wire ready
      obtain ⟨events, order, tail⟩ := tail_wire_aux (limits := Many.Internal.forWidth limits.many fields.length)
        wf distinct (initialCursor limits pass bindings cursor) (binding_fields matched) []
      simpa [order] using And.intro matched tail

theorem read_wire {limits : Many.Delta.Limits} {input : KBytes} {trace : Many.Delta.Trace}
    (success : Many.Delta.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Many.Delta.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ :=
    Many.Internal.open_schema_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    Many.Internal.bases_wire wf _ _ _ _, rfl, after_bases_wire wf distinct⟩

private theorem batch_at {active : Dictionaries} {bases : Bases}
    {fields : List Dictionary.Field} {columns : List Column} {batch : Many.Batch}
    (observed : Many.ExpandedById bases fields columns batch)
    (agree : ∀ field ∈ fields, active field.id = bases.lookup field.id) :
    BatchAt active fields batch := by
  induction fields generalizing columns batch with
  | nil => cases columns <;> cases batch <;> simp_all [Many.ExpandedById, BatchAt]
  | cons field fields ih =>
    cases columns with
    | nil => contradiction
    | cons column columns =>
      cases batch with
      | nil => contradiction
      | cons first rest =>
        obtain ⟨base, lookup, _, expanded, tail⟩ := observed
        exact ⟨base, (agree field (by simp)).trans lookup, expanded,
          ih tail (fun other member => agree other (List.mem_cons_of_mem _ member))⟩

private theorem tail_reference {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {before : Cursor} {events : List Event} {stop : Many.Delta.Termination}
    (wire : TailWire limits input fields before events stop)
    (shape : before.bindings.map Prod.fst = fields) {active : Dictionaries}
    (agree : ∀ field ∈ fields, active field.id = (snapshot before.bindings).lookup field.id) :
    ReferencePrefix fields active events := by
  induction wire generalizing active with
  | refused => trivial
  | marker => trivial
  | next event _ ih =>
    have afterShape := (event_shape event).trans shape
    cases event with
    | record _ original =>
      obtain ⟨_, _, _, _, record, _⟩ := original.frame
      obtain ⟨_, _, _, _, _, _, observed⟩ := record
      exact ⟨batch_at observed agree, ih afterShape agree⟩
    | append _ _ found _ _ _ =>
      obtain ⟨field, member, same⟩ := lookup_declared found
      rw [shape] at member
      have lookup := agree field member
      rw [same, ← lookup_snapshot, found] at lookup
      refine ⟨by simp [lookup], ih afterShape ?_⟩
      intro other inSchema
      simp only [Cursor.afterAppend, Cursor.consumeAppend, snapshot_append, appendAt]
      split
      · rename_i sameId
        rw [← sameId, agree other inSchema]
      · exact agree other inSchema

theorem trace_reference {limits : Many.Delta.Limits} {input : KBytes} {trace : Many.Delta.Trace}
    (wire : TraceWire limits input trace) :
    ReferencePrefix trace.fields (fun id => trace.bases.lookup id) trace.events := by
  obtain ⟨_, pass, _, _, _, _, _, bases, tail⟩ := wire.schema
  unfold AfterBasesWire at tail
  split at tail
  · simp [tail.1, ReferencePrefix]
  · split at tail
    · simp [tail.1, ReferencePrefix]
    · obtain ⟨matched, rest⟩ := tail
      have shape := binding_fields matched
      rw [bases]
      exact tail_reference rest shape (matches_agree matched (snapshot_matches shape wire.distinct))

theorem record_snapshot {fields : List Dictionary.Field} {active : Dictionaries}
    {earlier later : List Event} {batch : Many.Batch}
    (observed : ReferencePrefix fields active (earlier ++ .record batch :: later)) :
    BatchAt (replay active earlier) fields batch := by
  induction earlier generalizing active with
  | nil => exact observed.1
  | cons event earlier ih =>
    cases event with
    | append id values => exact ih observed.2
    | record _ => exact ih observed.2

private theorem batch_after_append {fields : List Dictionary.Field} {active : Dictionaries}
    {batch : Many.Batch} (observed : BatchAt active fields batch) (id : Int) (entries : DictionaryValues) :
    BatchAt (appendAt active id entries) fields batch := by
  induction fields generalizing batch with
  | nil => cases batch <;> simp_all [BatchAt]
  | cons field fields ih =>
    cases batch with
    | nil => contradiction
    | cons column rest =>
      obtain ⟨values, found, expanded, tail⟩ := observed
      by_cases equal : field.id = id
      · have named : active id = some values := equal ▸ found
        exact ⟨values ++ entries, by simp [appendAt, equal, named],
          Stream.Delta.referenceExpand_append expanded, ih tail⟩
      · exact ⟨values, by simp [appendAt, equal, found], expanded, ih tail⟩

private theorem batch_after_replay {fields : List Dictionary.Field} {active : Dictionaries}
    {batch : Many.Batch} (observed : BatchAt active fields batch) (events : List Event) :
    BatchAt (replay active events) fields batch := by
  induction events generalizing active with
  | nil => exact observed
  | cons event events ih =>
    cases event with
    | append id values => exact ih (batch_after_append observed id values)
    | record _ => exact ih observed

private theorem replay_append (active : Dictionaries) (earlier later : List Event) :
    replay active (earlier ++ later) = replay (replay active earlier) later := by
  induction earlier generalizing active with
  | nil => rfl
  | cons event rest ih => cases event <;> simp [replay, ih]

theorem record_preserved {fields : List Dictionary.Field} {active : Dictionaries}
    {earlier later : List Event} {batch : Many.Batch}
    (observed : ReferencePrefix fields active (earlier ++ .record batch :: later)) :
    BatchAt (replay active (earlier ++ .record batch :: later)) fields batch := by
  rw [replay_append]
  exact batch_after_replay (record_snapshot observed) (.record batch :: later)

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many.Delta
