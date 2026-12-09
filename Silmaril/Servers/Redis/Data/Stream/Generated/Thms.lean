module

public import Silmaril.Servers.Redis.Data.Stream.Generated.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated

/-- Explicit-ID stream commands keep the landed semantics. -/
theorem step_explicit (now : UInt64) (store : Store) (command : Stream.Command) :
    step now store (.explicit command) = Stream.step store command := rfl

/-- The typed milliseconds form gives the same response and store at every logical time. -/
theorem step_milliseconds_time_independent (now₁ now₂ : UInt64) (store : Store) (key : Key)
    (ms : UInt64) (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes))
    (noMkstream : Bool) :
    step now₁ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) =
      step now₂ store (.xadd key (.milliseconds ms) fieldValue more noMkstream) := by
  rfl

/-- `millisecondsStep` is the generated handler at any logical time. -/
theorem millisecondsStep_eq (now : UInt64) (store : Store) (key : Key) (ms : UInt64)
    (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes)) (noMkstream : Bool) :
    millisecondsStep store key ms fieldValue more noMkstream =
      step now store (.xadd key (.milliseconds ms) fieldValue more noMkstream) := by
  rfl

/-- Stream IDs are ordered lexicographically by milliseconds, then sequence. -/
theorem compare_lt_iff (a b : ID) :
    compare a b = .lt ↔ a.ms < b.ms ∨ a.ms = b.ms ∧ a.seq < b.seq :=
  Proofs.Servers.Redis.Data.Stream.Generated.compare_lt_iff a b

/-- Below `ID.max`, `*` always derives an ID above the last one, whatever the clock reads. -/
theorem auto_advance (now : UInt64) {last : ID} (h : last ≠ ID.max) :
    ∃ id, candidate now last .auto = some id ∧ compare last id = .lt :=
  Proofs.Servers.Redis.Data.Stream.Generated.auto_advance now h

/-- `<ms>-*` succeeds exactly when `ms` is ahead of the last ID's milliseconds, or equal to it
with sequence room left. -/
theorem milliseconds_advance (now ms : UInt64) (last : ID) :
    (∃ id, candidate now last (.milliseconds ms) = some id ∧ compare last id = .lt) ↔
      last.ms < ms ∨ last.ms = ms ∧ last.seq ≠ ID.maxComponent :=
  Proofs.Servers.Redis.Data.Stream.Generated.milliseconds_advance now ms last

/-- A derived ID that passes the handler's check is never `0-0`. -/
theorem nonzero_of_advance {last id : ID} (h : compare last id = .lt) :
    compare ID.min id = .lt :=
  Proofs.Servers.Redis.Data.Stream.Generated.nonzero_of_advance h

/-- With a nonzero derived ID, generated XADD is the landed explicit XADD of that ID,
including the wrong-type, NOMKSTREAM, exhausted and not-increasing outcomes. -/
theorem execute_xadd_explicit {now : UInt64} {store : Store} {key : Key} {spec : IDSpec}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool} {id : ID}
    (derived : candidate now (lastGenerated store key) spec = some id) (nonzero : id ≠ ID.min) :
    execute now store (.xadd key spec fieldValue more noMkstream) =
      Stream.execute store (.xadd key ⟨id, fieldValue, more⟩ noMkstream) :=
  Proofs.Servers.Redis.Data.Stream.Generated.execute_xadd_explicit derived nonzero

/-- Without NOMKSTREAM, generated XADD on a missing key always creates a one-entry stream. -/
theorem step_xadd_missing (now : UInt64) {store : Store} {key : Key} (spec : IDSpec)
    (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes)) (missing : store key = none) :
    ∃ id, candidate now ID.min spec = some id ∧ compare ID.min id = .lt ∧
      step now store (.xadd key spec fieldValue more) =
        (.ok id.reply, store.write key (some (.stream ⟨[⟨id, fieldValue, more⟩], id⟩))) :=
  Proofs.Servers.Redis.Data.Stream.Generated.step_xadd_missing now spec fieldValue more missing

/-- `XADD key *` on a stream below `ID.max` always appends, for any logical time. -/
theorem step_xadd_auto (now : UInt64) {store : Store} {key : Key} {value : Value}
    (fieldValue : Bytes × Bytes) (more : List (Bytes × Bytes)) (noMkstream : Bool)
    (stored : store key = some (.stream value)) (open_ : value.lastGenerated ≠ ID.max) :
    ∃ id, candidate now value.lastGenerated .auto = some id ∧
      compare value.lastGenerated id = .lt ∧
      step now store (.xadd key .auto fieldValue more noMkstream) =
        (.ok id.reply, store.write key (some (.stream (value.append ⟨id, fieldValue, more⟩)))) :=
  Proofs.Servers.Redis.Data.Stream.Generated.step_xadd_auto now fieldValue more noMkstream
    stored open_

/-- Generated XADD keeps every stream in the store valid. -/
theorem step_xadd_valid {now : UInt64} {store next : Store} {key : Key} {spec : IDSpec}
    {fieldValue : Bytes × Bytes} {more : List (Bytes × Bytes)} {noMkstream : Bool}
    {response : Response} (valid : StreamsValid store)
    (h : step now store (.xadd key spec fieldValue more noMkstream) = (response, next)) :
    StreamsValid next :=
  Proofs.Servers.Redis.Data.Stream.Generated.step_xadd_valid valid h

/-- Errors leave the store unchanged. -/
theorem error_preserves_store {now : UInt64} {store next : Store} {command : Command}
    {reason : Error} (h : step now store command = (.error reason, next)) : next = store :=
  Proofs.Servers.Redis.Data.Stream.Generated.error_preserves_store h

end Silmaril.Servers.Redis.Data.Stream.Generated
