module

public import Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec.Defs
import Silmaril.Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.Basic

public section

namespace Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec

/-- The executable batch replay satisfies its relational specification:
the operations form a legal sequential run of `timedStep` from the initial
store with the shared snapshot, and their requests match the shared trace. -/
theorem execBatch_sound (now : UInt64) (store₀ : Store) (batch : Batch) :
    BatchResult now store₀ batch (execBatchFull now store₀ batch).1
      (execBatchFull now store₀ batch).2 :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execBatch_sound now store₀ batch

/-- The relational batch result holds for given responses and final store if
and only if they equal those of the executable `execBatch`. Since `timedStep`
is a total function, the relational characterization uniquely determines the
responses and final store given the batch and shared snapshot. -/
theorem execBatch_iff (now : UInt64) (store₀ : Store) (batch : Batch)
    (replies : List Response) (store₁ : Store) :
    ExecResult now store₀ batch replies store₁ ↔
    execResponses now store₀ batch = replies ∧
      (execBatch now store₀ batch).2 = store₁ :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execBatch_iff now store₀ batch replies store₁

/-- The response list has the same length as the batch. -/
theorem execResponses_length (now : UInt64) (store : Store) (batch : Batch) :
    (execResponses now store batch).length = batch.length :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execResponses_length now store batch

/-- If every command in a batch is clock-insensitive, then any two shared
snapshots produce the same responses and the same final store. -/
theorem clockInsensitive_batch {now₁ now₂ : UInt64} {store : Store} {batch : Batch}
    (h : batchClockInsensitive batch) :
    execBatch now₁ store batch = execBatch now₂ store batch :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.clockInsensitive_batch h

/-- `ExecResult` is equivalent to `TypedExec.atomicWith (Atomic.ofFun (slotStep now))`:
the FIFO is a single outer-step atomic EXEC with no intervening commands. This bridges
the shared-snapshot replay to the outer EXEC characterization, proving the FIFO is one
atomic outer step rather than only naming it atomic. -/
theorem execResult_iff_atomicWith (now : UInt64) (s : Store) (batch : Batch)
    (replies : List Response) (s' : Store) :
    ExecResult now s batch replies s' ↔
      TypedExec.atomicWith (Silmaril.Servers.State.Atomic.ofFun (slotStep now)) s
        (.exec batch.toList) (.exec replies) s' :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.execResult_iff_atomicWith
    now s batch replies s'

/-- For any legal replay ops from a `BatchResult`, the origin index at position `i`
recovers the queued command `batch.toList[i]?`. This is the general version of the
concrete origin-indexing checks: it derives from the `TraceResult` hypothesis without
requiring relational op IDs. -/
theorem originIndex_eq (now : UInt64) (store₀ store₁ : Store) (batch : Batch)
    (ops : List (Silmaril.Servers.State.Op (UInt64 × Generated.Command) Response))
    (h : BatchResult now store₀ batch ops store₁) (i : Nat) :
    originIndex ops i = batch.toList[i]? :=
  Proofs.Servers.Redis.Data.Stream.Generated.ClockedExec.originIndex_eq
    now store₀ store₁ batch ops h i

end Silmaril.Servers.Redis.Data.Stream.Generated.ClockedExec
