module

public import Silmaril.Servers.Redis.ClockedTransaction.Watch.Overlap.Defs
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.B4
import Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy

public section

namespace Silmaril.Servers.Redis.ClockedTransaction.Watch

open Data (Limits)

/-- Exact typed B4 dispatch when starting with empty listeners and an admitted call.
The comparison includes the full B4 queue state and every executed origin, reply and post-state. -/
theorem dispatch_b4 (limits : Limits) (s : ClockedTransaction.State)
    (call : Invocation ClockedTransaction.Action) (allowed : B4Admitted limits s call) :
    ∃ result, dispatch limits (State.ofB4 s) (call.map .transaction) = .ok result ∧
      let expected := ClockedTransaction.dispatch limits s call
      result.reply = some (liftB4Reply expected.1) ∧
      result.slots.map ExecutedSlot.erase = expected.2.1.map some ∧
      result.after = State.ofB4 expected.2.2 :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.dispatch_b4 limits s call allowed

theorem advance_b4 (limits : Limits) (s : ClockedTransaction.State) (now : Lifetime.Millis)
    (forward : s.server.now.val ≤ now.val) :
    let next := { s with server := { s.server with now } }
    ClockedTransaction.runStep limits s (.advance now) = some (none, [], next) ∧
    runStep limits (State.ofB4 s) (.advance now) = .ok ⟨none, [], [], State.ofB4 next⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.advance_b4 limits s now forward

theorem sample_b4 (limits : Limits) (s : ClockedTransaction.State) (db : Nat) (key : Key)
    (before : Data.ClockedStore.Database) (configured : s.server.database db = some before) :
    ∃ events, let next := { s with server := s.server.sample db key }
      ClockedTransaction.runStep limits s (.sample db key) = some (none, [], next) ∧
      runStep limits (State.ofB4 s) (.sample db key) =
        .ok ⟨none, [], events, State.ofB4 next⟩ :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.sample_b4 limits s db key before configured

namespace Legacy

open Lifetime (Millis)
open ClockedTransaction.Overlap.Legacy (Position)

/-- Exact decoded legacy WATCH replies and state on the shared persistent profile.
The result retains typed slot origins. Legacy compares the per-client registration list,
with no across-client watcher order or expiry observations. -/
theorem dispatch_legacy (limits : Limits) (position : Position) (now : Millis)
    (s : State) (old : Server) (client occurrence : Nat) (request : Request)
    (agree : Agrees position now s old) (admitted : Admitted limits old client request) :
    ∃ result, dispatch limits s (liftCall position client occurrence request) = .ok result ∧
      let expected := old.dispatch client request
      result.reply.map reply = some (liftResponse expected.1) ∧ Agrees position now result.after expected.2 :=
  @Silmaril.Proofs.Servers.Redis.ClockedTransaction.Watch.Legacy.dispatch_legacy limits position now s old client occurrence request agree admitted

end Legacy
end Silmaril.Servers.Redis.ClockedTransaction.Watch
