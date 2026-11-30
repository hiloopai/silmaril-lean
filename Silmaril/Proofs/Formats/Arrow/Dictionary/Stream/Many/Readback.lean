module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Many.Defs
import Silmaril.Formats.Arrow.Dictionary.Stream.Thms
import Silmaril.Formats.Arrow.Body.Thms
import Silmaril.Formats.Arrow.Framing.Thms
import Silmaril.Formats.Arrow.Layout.Thms

public section

namespace Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many

open Silmaril.Formats.Arrow
open Silmaril.Formats.Arrow.Dictionary
open Silmaril.Formats.Arrow.Dictionary.Stream
open Silmaril.Formats.Arrow.Dictionary.Stream.Many
open Silmaril.Formats.Arrow.Dictionary.Stream.Many.Internal

private theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (success : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp_all [Bind.bind, Except.bind]

private theorem mapError_ok {ε δ α : Type} {x : Except ε α} {f : ε → δ} {a : α}
    (success : x.mapError f = .ok a) : x = .ok a := by
  cases x <;> simp_all [Except.mapError]

private theorem base_body_wire {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {seen : Bases} {cursor : Cursor} {entries size : Nat} {message : BatchMessage}
    {id : Int} {delta : Bool} {base : BaseStep}
    (wf : input.wf = true) (wire : MessageWire limits input cursor.offset size message)
    (kind : message.kind = .dictionary id delta)
    (declared : ∃ field ∈ fields, field.id = id) (fresh : seen.lookup id = none)
    (success : readBaseBody limits input cursor entries size message id delta = .ok base) :
    BaseWire limits input fields seen cursor entries base := by
  cases delta with
  | true => contradiction
  | false =>
    simp only [readBaseBody, readBaseBodyWith, Bool.false_eq_true, ite_false] at success
    split at success
    · contradiction
    rename_i entryBound
    split at success
    · contradiction
    rename_i workBound
    cases decoded : Stream.Internal.readColumn limits input (cursor.offset + 8 + size) message
        Stream.Internal.valueField with
    | error cause => simp [decoded, Except.map, Except.mapError, Bind.bind, Except.bind] at success
    | ok column =>
      simp [decoded, Except.map, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
      subst base
      exact ⟨declared, fresh, size, message, column, wire, kind,
        Stream.Internal.column_wire wf decoded, rfl,
        Nat.le_of_not_gt entryBound, rfl, Nat.le_of_not_gt workBound, rfl⟩

private theorem next_base_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {seen : Bases} {missing entries : Nat} {cursor : Cursor}
    {base : BaseStep} (wf : input.wf = true)
    (success : nextBase limits input fields seen missing entries cursor = .ok base) :
    BaseWire limits input fields seen cursor entries base := by
  unfold nextBase nextBaseWith at success
  split at success
  · contradiction
  obtain ⟨result, read, success⟩ := bind_ok success
  cases result with
  | none => contradiction
  | some frame =>
    obtain ⟨size, message⟩ := frame
    cases kind : message.kind with
    | record => simp [kind, throw] at success
    | dictionary id delta =>
      simp only [kind] at success
      cases declared : fields.find? (fun field => field.id == id) with
      | none => simp [declared, throw] at success
      | some field =>
        cases fresh : seen.lookup id with
        | some previous => simp [declared, fresh] at success
        | none =>
          simp only [declared, fresh, Option.isSome_none, Bool.false_eq_true, ite_false] at success
          exact base_body_wire wf (Stream.Internal.next_wire wf (mapError_ok read))
            kind ⟨field, List.mem_of_find?_eq_some declared, beq_iff_eq.mp (List.find?_some (p := fun field : Dictionary.Field => field.id == id) declared)⟩ fresh success

theorem bases_wire {limits : Stream.Limits} {input : KBytes} {fields : List Dictionary.Field}
    (wf : input.wf = true) (fuel entries : Nat) (cursor : Cursor) (seen : Bases) :
    BasesWire limits input fields fuel entries cursor seen
      (readBases limits input fields fuel entries cursor seen) := by
  cases fuel with
  | zero => exact .complete
  | succ more =>
    rw [readBases, readBasesWith]
    cases next : nextBase limits input fields seen (more + 1) entries cursor with
    | error cause => exact .failed next
    | ok base =>
      exact .base (next_base_wire wf next)
        (bases_wire wf more base.entries base.next ((base.id, base.values) :: seen))
termination_by fuel

theorem binding_match {bases : Bases} {fields : List Dictionary.Field} {bindings : Bindings}
    (success : bindFields bases fields = .ok bindings) : BindingsMatch bases fields bindings := by
  induction fields generalizing bindings with
  | nil => cases success; trivial
  | cons field fields ih =>
    unfold bindFields at success
    cases found : bases.lookup field.id with
    | none => simp [found, throw] at success
    | some values =>
      simp only [found] at success
      obtain ⟨rest, tail, exactList⟩ := bind_ok success
      cases exactList
      exact ⟨rfl, by simpa only [List.toList_toArray] using found, ih tail⟩

private theorem expand_wire {bases : Bases} {fields : List Dictionary.Field} {bindings : Bindings}
    {columns : List Column} {batch : Many.Batch} (matched : BindingsMatch bases fields bindings)
    (success : expandColumns bindings columns = .ok batch) :
    ExpandedById bases fields columns batch := by
  induction fields generalizing bindings columns batch with
  | nil =>
    cases bindings with
    | cons => contradiction
    | nil => cases columns <;> cases success <;> trivial
  | cons field fields ih =>
    cases bindings with
    | nil => contradiction
    | cons binding bindings =>
      obtain ⟨bound, values⟩ := binding
      obtain ⟨rfl, valueAtId, matched⟩ := matched
      cases columns with
      | nil => contradiction
      | cons column columns =>
        unfold expandColumns at success
        obtain ⟨decoded, expansion, success⟩ := bind_ok success
        obtain ⟨rest, tail, exactBatch⟩ := bind_ok success
        cases exactBatch
        refine ⟨values.toList, valueAtId, rfl, ?_, ih matched tail⟩
        have checked := mapError_ok expansion
        rw [← Array.toArray_toList (xs := values)] at checked
        rw [← Stream.expand_reference, checked]
        rfl

theorem physical_columns_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {fields : List Silmaril.Formats.Arrow.Field} {message : BatchMessage} {columns : List Column}
    (wf : input.wf = true) (success : readPhysicalColumns limits input start fields message = .ok columns) :
    ∃ body : KBytes, body.len = message.bodyLength ∧
      body.toList = (input.toList.drop start).take message.bodyLength ∧
      message.metadata.Fits fields body.len ∧
      Body.ColumnsWire body fields message.metadata.nodes
        message.metadata.buffers columns := by
  unfold readPhysicalColumns at success
  obtain ⟨body, readBodyOk, success⟩ := bind_ok success
  obtain ⟨frame, validated, decoded⟩ := bind_ok success
  have valid := mapError_ok validated
  have fits := (validateBatch_iff ..).mp ⟨frame, valid⟩
  unfold validateBatch at valid
  simp [fits] at valid
  subst frame
  have bytes := body_exact wf (mapError_ok readBodyOk)
  exact ⟨body, bytes.1, bytes.2, fits, (Body.readColumns_iff ..).mp (mapError_ok decoded)⟩

theorem decode_record_wire {limits : Stream.Limits} {input : KBytes} {start : Nat}
    {fields : List Dictionary.Field} {bases : Bases} {bindings : Bindings}
    {message : BatchMessage} {batch : Many.Batch}
    (wf : input.wf = true) (matched : BindingsMatch bases fields bindings)
    (success : decodeRecord limits input start fields bindings message = .ok batch) :
    RecordWire input start fields bases message batch := by
  unfold decodeRecord at success
  obtain ⟨columns, decoded, expanded⟩ := bind_ok success
  obtain ⟨body, length, bytes, fits, columnsWire⟩ := physical_columns_wire wf decoded
  exact ⟨body, columns, length, bytes, fits, columnsWire, expand_wire matched expanded⟩

theorem record_body_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {bases : Bases} {bindings : Bindings}
    {cursor : Cursor} {rows size : Nat} {message : BatchMessage} {result : Option RecordStep}
    (wf : input.wf = true) (matched : BindingsMatch bases fields bindings)
    (wire : MessageWire limits input cursor.offset size message) (kind : message.kind = .record)
    (success : readRecordBody limits input fields bindings cursor rows size message = .ok result) :
    ∃ accepted, result = some accepted ∧ RecordStepWire limits input fields bases cursor rows accepted := by
  dsimp only [readRecordBody] at success
  split at success
  · contradiction
  rename_i rowsBound
  split at success
  · contradiction
  rename_i workBound
  obtain ⟨batch, decoded, success⟩ := bind_ok success
  cases success
  exact ⟨_, rfl, size, message, wire, kind, decode_record_wire wf matched decoded,
    Nat.le_of_not_gt rowsBound, rfl, Nat.le_of_not_gt workBound, rfl⟩

theorem eos_wire {limits : Stream.Limits} {input : KBytes} {offset : Nat}
    (wf : input.wf = true) (success : Stream.Internal.readNext limits input offset = .ok none) :
    EnvelopeWire limits.ipc input.toList offset .eos := by
  unfold Stream.Internal.readNext at success
  obtain ⟨envelope, read, success⟩ := bind_ok success
  cases envelope with
  | eos => exact (readEnvelope_iff _ _ _ _ wf).mp (mapError_ok read)
  | metadata size =>
    obtain ⟨_, _, success⟩ := bind_ok success
    simp [Pure.pure, Except.pure] at success

theorem next_record_frame_using_wire {α : Type}
    {parse : Silmaril.Formats.Arrow.Limits → KBytes → Except Silmaril.Formats.Arrow.Error BatchMessage} {limits : Stream.Limits} {input : KBytes}
    {bases : List (Int × α)} {fuel : Nat} {cursor : Cursor} {result : Option (Nat × BatchMessage)}
    (wf : input.wf = true) (success : nextRecordFrame limits input bases fuel cursor
      (Stream.Internal.readNextUsing parse limits input) = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some (size, message) =>
      fuel ≠ 0 ∧ MessageWireUsing parse limits input cursor.offset size message ∧ message.kind = .record := by
  unfold nextRecordFrame at success
  split at success
  · contradiction
  obtain ⟨frame, opened, success⟩ := bind_ok success
  cases frame with
  | none =>
    cases success
    exact Stream.Internal.eos_using_wire wf (mapError_ok opened)
  | some frame =>
    obtain ⟨size, message⟩ := frame
    cases kind : message.kind with
    | dictionary id delta =>
      simp only [kind] at success
      split at success
      · contradiction
      · split at success <;> contradiction
    | record =>
      simp only [kind] at success
      split at success
      · contradiction
      rename_i hasFuel
      cases success
      exact ⟨hasFuel, Stream.Internal.next_using_wire wf (mapError_ok opened), kind⟩

theorem next_record_frame_wire {α : Type} {limits : Stream.Limits} {input : KBytes}
    {bases : List (Int × α)} {fuel : Nat} {cursor : Cursor} {result : Option (Nat × BatchMessage)}
    (wf : input.wf = true) (success : nextRecordFrame limits input bases fuel cursor = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some (size, message) =>
      fuel ≠ 0 ∧ MessageWire limits input cursor.offset size message ∧ message.kind = .record :=
  by
    have wire := next_record_frame_using_wire wf success
    cases result with
    | none => exact wire
    | some frame =>
      obtain ⟨size, message⟩ := frame
      obtain ⟨fuel, original, kind⟩ := wire
      exact ⟨fuel, ⟨original.envelope, original.metadataBytes, original.metadata⟩, kind⟩

private theorem next_record_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {bases : Bases} {bindings : Bindings} {fuel rows : Nat}
    {cursor : Cursor} {result : Option RecordStep} (wf : input.wf = true)
    (matched : BindingsMatch bases fields bindings)
    (success : nextRecord limits input fields bases bindings fuel rows cursor = .ok result) :
    match result with
    | none => EnvelopeWire limits.ipc input.toList cursor.offset .eos
    | some accepted => fuel ≠ 0 ∧ RecordStepWire limits input fields bases cursor rows accepted := by
  unfold nextRecord at success
  obtain ⟨frame, opened, decoded⟩ := bind_ok success
  have wire := next_record_frame_wire wf opened
  cases frame with
  | none => cases decoded; exact wire
  | some pair =>
    obtain ⟨size, message⟩ := pair
    obtain ⟨hasFuel, original, kind⟩ := wire
    obtain ⟨accepted, rfl, record⟩ := record_body_wire wf matched original kind decoded
    exact ⟨hasFuel, record⟩

private theorem records_wire {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {bases : Bases} {bindings : Bindings} (wf : input.wf = true)
    (matched : BindingsMatch bases fields bindings) (fuel rows : Nat) (cursor : Cursor) :
    let result := readRecords limits input fields bases bindings fuel rows cursor
    RecordsWire limits input fields bases bindings fuel rows cursor result.1 result.2 := by
  dsimp only
  rw [readRecords]
  cases next : nextRecord limits input fields bases bindings fuel rows cursor with
  | error cause => exact .failed next
  | ok result =>
    have original := next_record_wire wf matched next
    cases result with
    | none => exact .marker original
    | some accepted =>
      cases fuel with
      | zero => exact False.elim (original.1 rfl)
      | succ more =>
        exact .record original.2 (records_wire wf matched more accepted.rows accepted.next)
termination_by fuel

theorem prepare_wire {fields : List Dictionary.Field} {bases : Bases} {cursor next : Cursor}
    {entriesUsed : Nat} {bindings : Bindings}
    (prepared : prepare fields bases cursor entriesUsed = .ok (bindings, next)) :
    BindingsMatch bases fields bindings := by
  dsimp only [prepare] at prepared
  split at prepared
  · contradiction
  obtain ⟨_, bound, same⟩ := bind_ok prepared
  cases same
  exact binding_match bound

private theorem finish_bases_wire {limits : Many.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {pass : BasePass} (wf : input.wf = true) :
    let result := match pass.failure with
      | some cause => ([], pass.cursor.fail cause)
      | none =>
        match prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
        | .error cause => ([], pass.cursor.fail cause)
        | .ok (bindings, next) =>
          readRecords (forWidth limits fields.length) input fields pass.seen.reverse bindings
            limits.stream.ipc.batches limits.stream.totalRows next
    AfterBasesWire limits input fields pass result.1 result.2 := by
  dsimp only [AfterBasesWire]
  cases pass.failure with
  | some cause => exact ⟨rfl, rfl⟩
  | none =>
    cases prepared : prepare fields pass.seen.reverse pass.cursor (limits.stream.entries - pass.entries) with
    | error cause => exact ⟨rfl, rfl⟩
    | ok pair =>
      obtain ⟨bindings, next⟩ := pair
      have matched := prepare_wire prepared
      exact ⟨matched, records_wire wf matched _ _ _⟩

theorem open_schema_wire {limits : Many.Limits} {input : KBytes} {fields : List Dictionary.Field}
    {cursor : Cursor} (opened : openSchema limits input = .ok (fields, cursor)) :
    input.len ≤ limits.stream.wireBytes ∧ input.wf = true ∧ (fields.map (·.id)).Nodup ∧
    ∃ size, EnvelopeWire limits.stream.ipc input.toList 0 (.metadata size) ∧
      (input.slice 8 size).toList = (input.toList.drop 8).take size ∧
      readDictionaryFields limits.stream.ipc (input.slice 8 size) = .ok fields ∧
      schemaWork fields.length ≤ limits.work ∧
      cursor = ⟨0, 8 + size, limits.work - schemaWork fields.length⟩ := by
  unfold openSchema at opened
  split at opened
  · contradiction
  obtain ⟨⟨size, parsed⟩, readSchema, opened⟩ := bind_ok opened
  dsimp only at opened
  split at opened
  · contradiction
  rename_i work
  split at opened
  · rename_i distinct
    cases opened
    obtain ⟨budget, wf, envelope, bytes, schema⟩ := Stream.Internal.openWith_wire (mapError_ok readSchema)
    exact ⟨budget, wf, distinct, size, envelope, bytes, schema, Nat.le_of_not_gt work, rfl⟩
  · contradiction

theorem read_wire {limits : Many.Limits} {input : KBytes} {trace : Many.Trace}
    (success : Many.read limits input = .ok trace) : TraceWire limits input trace := by
  unfold Many.read at success
  obtain ⟨⟨fields, cursor⟩, opened, success⟩ := bind_ok success
  cases success
  obtain ⟨budget, wf, distinct, size, envelope, bytes, schema, work, rfl⟩ := open_schema_wire opened
  exact ⟨budget, wf, distinct, size, _, envelope, bytes, schema, work,
    bases_wire wf _ _ _ _, rfl, finish_bases_wire wf⟩

private theorem seen_distinct {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {fuel entries : Nat} {cursor : Cursor} {seen : Bases}
    {pass : BasePass} (wire : BasesWire limits input fields fuel entries cursor seen pass)
    (distinct : (seen.map Prod.fst).Nodup) : (pass.seen.map Prod.fst).Nodup := by
  induction wire with
  | complete => exact distinct
  | failed _ => exact distinct
  | base original _ ih =>
    apply ih
    refine List.nodup_cons.mpr ⟨?_, distinct⟩
    intro member
    obtain ⟨pair, mem, id⟩ := List.mem_map.mp member
    have different := List.lookup_eq_none_iff.mp original.fresh pair mem
    simp [id] at different

theorem distinct_base_ids {limits : Many.Limits} {input : KBytes} {trace : Many.Trace}
    (wire : TraceWire limits input trace) : (trace.bases.map Prod.fst).Nodup := by
  obtain ⟨_, _, _, _, _, _, bases, ordered, _⟩ := wire.schema
  rw [ordered]
  have distinct := seen_distinct bases (by simp)
  simpa using (List.reverse_perm (List.map Prod.fst _)).nodup_iff.mpr distinct

private theorem lookup_of_member {bases : Bases} {id : Int} {values : DictionaryValues}
    (distinct : (bases.map Prod.fst).Nodup) (member : (id, values) ∈ bases) :
    bases.lookup id = some values := by
  induction bases with
  | nil => simp at member
  | cons pair rest ih =>
    rcases List.mem_cons.mp member with head | tail
    · subst pair
      exact List.lookup_cons_self
    · obtain ⟨fresh, earlier⟩ := List.nodup_cons.mp distinct
      have other : id ≠ pair.1 := by
        intro same
        apply fresh
        exact List.mem_map.mpr ⟨(id, values), tail, same⟩
      obtain ⟨otherId, otherValues⟩ := pair
      have compare : (id == otherId) = false := by
        cases h : id == otherId
        · rfl
        · exact False.elim (other (beq_iff_eq.mp h))
      simpa [List.lookup_cons, compare] using ih earlier tail

theorem lookup_permuted {bases permuted : Bases} (distinct : (bases.map Prod.fst).Nodup)
    (permutation : bases.Perm permuted) (id : Int) : bases.lookup id = permuted.lookup id := by
  cases first : bases.lookup id with
  | none =>
    symm
    exact List.lookup_eq_none_iff.mpr fun pair mem =>
      List.lookup_eq_none_iff.mp first pair (permutation.mem_iff.mpr mem)
  | some values =>
    symm
    obtain ⟨_, _, original, _⟩ := List.lookup_eq_some_iff.mp first
    have member : (id, values) ∈ bases := by simp [original]
    exact lookup_of_member ((permutation.map Prod.fst).nodup_iff.mp distinct)
      (permutation.mem_iff.mp member)

private theorem record_member {limits : Stream.Limits} {input : KBytes}
    {fields : List Dictionary.Field} {bases : Bases} {bindings : Bindings} {fuel rows : Nat}
    {cursor : Cursor} {batches : List Many.Batch} {stop : Many.Termination} {batch : Many.Batch}
    (wire : RecordsWire limits input fields bases bindings fuel rows cursor batches stop)
    (member : batch ∈ batches) :
    ∃ offset size message, MessageWire limits input offset size message ∧ message.kind = .record ∧
      RecordWire input (offset + 8 + size) fields bases message batch := by
  induction wire with
  | failed => simp at member
  | marker => simp at member
  | record original _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · obtain ⟨size, message, frame, kind, record, _⟩ := original.frame
      exact ⟨_, size, message, frame, kind, record⟩
    · exact ih tail

theorem batch_uses_schema_ids {limits : Many.Limits} {input : KBytes} {trace : Many.Trace}
    {batch : Many.Batch} (wire : TraceWire limits input trace) (member : batch ∈ trace.batches) :
    ∃ offset size message,
      MessageWire (forWidth limits trace.fields.length) input offset size message ∧
      message.kind = .record ∧
      RecordWire input (offset + 8 + size) trace.fields trace.bases message batch := by
  obtain ⟨_, pass, _, _, _, _, _, ordered, region⟩ := wire.schema
  rw [ordered]
  unfold AfterBasesWire at region
  split at region
  · simp [region.1] at member
  · dsimp only at region
    split at region
    · simp [region.1] at member
    · exact record_member region.2 member

end Silmaril.Proofs.Formats.Arrow.Dictionary.Stream.Many
