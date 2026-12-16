module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.RA

/-! # Finite DRF–SC for successful initialized byte lifetimes in concurrent SSA -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
open MixedScheduler (Rights Transfer)
open Protocol (RAState RAStep)
variable {X : Type} [SSA.Nom.Nominal Nat X] {q z y : Cut X} {root : Nat}
  {es : List Event} {e : Event} {m n : Mem} {s : RAState Nat} {o : Rights} {h k : Alloc.Heap}

/-- Metadata determines which backing bytes survive. No read value is checked in the premise. -/
theorem calls_iff {l : Ledger} (ok : l.admits e) :
    Calls (l.heap m) e h ↔ ∃ n, Protocol.step m e.action n ∧ h = (l.next e).heap n :=
  Proofs.calls_iff ok

/-- Both directions preserve all requests, replies and the complete final allocator state. -/
theorem calls_word (path : Execution (Offer root) q es z) :
    Execution Calls (q.ledger.heap m) es h ↔
      ∃ n, Execution Protocol.step m (es.map Event.action) n ∧ h = z.ledger.heap n :=
  Proofs.calls_word path

/-- Validity and death of every earlier generation persist through the word. -/
theorem table_safe (go : Execution Calls h es k) : h.table.SafeAfter k.table :=
  Proofs.table_safe go

/-- Initial assignments at virgin addresses may be chosen retrospectively.
All overlaps in the resulting path are ordered by `MixedScheduler.overlap_hb`. -/
theorem ra_prefix (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z)
    (mem : Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) s) :
    Execution Protocol.step m (es.map Event.action) (RA.finalMem s.bytes) ∧
    ∃ u v, Execution Transfer u (es.map Event.action) v ∧
      At root z.site (z.ledger.heap (RA.finalMem s.bytes)).bytes v := by
  obtain ⟨sc, u, v, tr, _, out⟩ := Proofs.replay inv path mem
  exact ⟨sc, u, v, tr, out⟩

/-- Match even the hidden backing bytes. No history restart or assumed DRF at a cut. -/
theorem ra_iff_sc (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z) :
    (∃ s, Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) s ∧
      RA.finalMem s.bytes = n) ↔ Execution Protocol.step m (es.map Event.action) n :=
  ⟨fun ⟨_, mem, eq⟩ => eq ▸ (ra_prefix inv path mem).1, Proofs.embed⟩

/-- SC and synchronized RA have exactly the same successful checked allocation observations. -/
theorem ra_iff_calls (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z) :
    (∃ s, Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) s ∧
      h = z.ledger.heap (RA.finalMem s.bytes)) ↔ Execution Calls (q.ledger.heap m) es h := by
  rw [calls_word path]
  simp_rw [← ra_iff_sc inv path]
  aesop

/-- The last ready, ticket-admissible offer need not have a feasible read reply. -/
theorem offered_permissions (inv : At root q.site (q.ledger.heap m).bytes o)
    (path : Execution (Offer root) q es z)
    (mem : Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) s)
    (last : Offer root z e y) : ∃ u v, Execution Transfer u (es.map Event.action ++ [e.action]) v :=
  Proofs.offered inv path mem last

/-- No first racing offer, for either policy, after any feasible RA prefix. -/
theorem ra_drf (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z)
    (mem : Execution RAStep (RAState.embed (RA.initial m)) (es.map Event.action) s)
    (last : Offer root z e y) (p : Policy) :
    detects p ((es.map Event.action).foldl record []) e.action = false := by
  obtain ⟨_, _, tr⟩ := offered_permissions inv path mem last
  exact MixedScheduler.clean_offer (MixedScheduler.transfer_clean tr p)

/-- The same result for prefixes of the actual checked allocator. -/
theorem calls_drf (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z)
    (mem : Execution Calls (q.ledger.heap m) es h) (last : Offer root z e y) (p : Policy) :
    detects p ((es.map Event.action).foldl record []) e.action = false := by
  obtain ⟨_, go, _⟩ := (ra_iff_calls inv path).mpr mem
  exact ra_drf inv path go last p

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
