module

public import Silmaril.Servers.Redis.Data.Hash.Counted.Defs
public import Silmaril.Servers.Redis.Data.Sequential.Thms
import Silmaril.Proofs.Servers.Redis.Data.Hash.Counted

public section

namespace Silmaril.Servers.Redis.Data.Hash.Counted

theorem hgetex_ordered (store : Store) (key : Key) (first : Bytes) (more : List Bytes)
    (entries : List Field) (found : lookup store key = .ok entries) :
    step store (.hgetex key first more) =
      (.ok (.array ((first :: more).map (fieldReply entries))), store) := by
  simp [step, execute, found, bind, Except.bind, pure, Except.pure]

theorem deletionSlots_length (entries : List Field) (fields : List Bytes) :
    (deletionSlots entries fields).length = fields.length := by
  simp [deletionSlots]

/-- At its first occurrence a field reports its original value. Later slots
for the same name are null, even when the original value was empty bytes. -/
theorem deletionSlots_getElem (entries : List Field) (fields : List Bytes) (index : Nat)
    (bound : index < fields.length) :
    (deletionSlots entries fields)[index]'(by simpa only [deletionSlots_length] using bound) =
      if (fields.take index).contains fields[index] then .null else fieldReply entries fields[index] := by
  simp [deletionSlots]

theorem hgetdel_ordered (store : Store) (key : Key) (first : Bytes) (more : List Bytes)
    (entries : List Field) (found : lookup store key = .ok entries)
    (spec : ReplySpec) (next : Store) (deleted : Hash.execute store (.hdel key first more) = .ok (spec, next)) :
    step store (.hgetdel key first more) =
      (.ok (.array (deletionSlots entries (first :: more))), next) := by
  simp [step, execute, found, deleted, bind, Except.bind, Except.map]

/-- The option-free read has the same reply and store as the old HMGET. -/
theorem execute_hgetex_agrees (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    (execute store (.hgetex key first more)).map (fun (reply, next) => (ReplySpec.exact reply, next)) =
      Hash.execute store (.hmget key first more) :=
  Proofs.Servers.Redis.Data.Hash.Counted.execute_hgetex_agrees store key first more

/-- HGETDEL changes the same bindings as HDEL on the same field list. -/
theorem execute_hgetdel_store (store : Store) (key : Key) (first : Bytes) (more : List Bytes) :
    (execute store (.hgetdel key first more)).map Prod.snd =
      (Hash.execute store (.hdel key first more)).map Prod.snd :=
  Proofs.Servers.Redis.Data.Hash.Counted.execute_hgetdel_store store key first more

theorem Condition.allows_fnx_iff (entries requested : List Field) :
    Condition.fnx.allows entries requested = true ↔
      ∀ entry ∈ requested, fieldValue entries entry.1 = none := by
  simp [Condition.allows]

theorem Condition.allows_fxx_iff (entries requested : List Field) :
    Condition.fxx.allows entries requested = true ↔
      ∀ entry ∈ requested, ∃ value, fieldValue entries entry.1 = some value := by
  simp [Condition.allows, Option.isSome_iff_exists]

theorem hsetex_failure (store : Store) (key : Key) (first : Field) (more : List Field)
    (condition : Condition) (keepTTL : Bool) (entries : List Field)
    (found : lookup store key = .ok entries) (denied : condition.allows entries (first :: more) = false) :
    step store (.hsetex key condition keepTTL first more) = (.ok (.integer 0), store) := by
  simp [step, execute, found, denied, bind, Except.bind, pure, Except.pure]

/-- A successful precheck commits the entire old HMSET update with an integer
success reply. -/
theorem execute_hsetex_commit (store : Store) (key : Key) (first : Field) (more : List Field)
    (condition : Condition) (keepTTL : Bool) (entries : List Field)
    (found : lookup store key = .ok entries) (allowed : condition.allows entries (first :: more) = true) :
    execute store (.hsetex key condition keepTTL first more) =
      (Hash.execute store (.hmset key first more)).map (fun (_, next) => (.integer 1, next)) :=
  Proofs.Servers.Redis.Data.Hash.Counted.execute_hsetex_commit
    store key first more condition keepTTL entries found allowed

/-- Unconditional HSETEX agrees with HMSET on errors and final store. -/
theorem execute_hsetex_unconditional (store : Store) (key : Key)
    (first : Field) (more : List Field) (keepTTL : Bool) :
    execute store (.hsetex key .unconditional keepTTL first more) =
      (Hash.execute store (.hmset key first more)).map (fun (_, next) => (.integer 1, next)) :=
  Proofs.Servers.Redis.Data.Hash.Counted.execute_hsetex_unconditional store key first more keepTTL

/-- The clock-free store makes KEEPTTL observationally inert. -/
theorem hsetex_keepTTL (store : Store) (key : Key) (condition : Condition)
    (first : Field) (more : List Field) :
    step store (.hsetex key condition true first more) =
      step store (.hsetex key condition false first more) := rfl

theorem atomicWithCounted_hash (limits : Limits) (store : Store) (command : Hash.Command)
    (response : Response) (next : Store) :
    atomicWithCounted limits store (.inl (.inr command)) response next ↔
      Hash.atomic store command response next := Iff.rfl

/-- Existing sequential logs keep exactly their prior legal outcomes. -/
theorem legalWithCounted_old_iff (limits : Limits) (store next : Store)
    (log : List (State.Op Sequential.RequestWithHash Response)) :
    State.Legal (atomicWithCounted limits) store (log.map (State.Op.map Sum.inl id)) next ↔
      State.Legal (Sequential.atomicWithHash limits) store log next :=
  Sequential.legal_map_iff Sum.inl _ _ (fun _ _ _ _ => Iff.rfl) store next log

end Silmaril.Servers.Redis.Data.Hash.Counted
