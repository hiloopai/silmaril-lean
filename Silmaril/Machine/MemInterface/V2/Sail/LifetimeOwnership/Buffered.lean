module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Comparison
public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.FIFO
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.FIFO

/-! # Drained lifetime actions with FIFO propagation between them -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership

open Silmaril.X86.MemoryModel.Tso RaceUB RangeOwnership
open MixedScheduler (Rights overlay)
variable {X : Type} [SSA.Nom.Nominal Nat X] {q z y : Cut X} {root : Nat}
  {es : List Event} {e : Event} {m n : Mem} {s d : XState Nat} {o : Rights}

/-- Every turn of this profile is also an existing mixed TSO backing turn. -/
theorem fifo_projects (go : Execution Buffered s es d) :
    Execution MixedScheduler.buffered s (es.map Event.action) d :=
  Proofs.fifo_projects go

/-- At an undrained endpoint, include the current owner's pending stores. -/
theorem tso_prefix (inv : At root q.site (q.ledger.heap m).bytes o)
    (path : Execution (Offer root) q es z) (mem : Execution Buffered (xembed m) es d) :
    ∃ r, Execution Protocol.step m (es.map Event.action) (overlay r d) ∧
      At root z.site (z.ledger.heap (overlay r d)).bytes r :=
  Proofs.tso_prefix inv path mem

/-- With drained endpoints the actual shared backing bytes agree. -/
theorem tso_iff_sc (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z) :
    Execution Buffered (xembed m) es (xembed n) ↔ Execution Protocol.step m (es.map Event.action) n := by
  refine ⟨fun go => ?_, Proofs.fifo_embed⟩
  obtain ⟨_, sc, _⟩ := tso_prefix inv path go
  simpa only [Proofs.drained] using sc

theorem tso_iff_calls {h : Alloc.Heap} (inv : At root q.site (q.ledger.heap m).bytes o)
    (path : Execution (Offer root) q es z) :
    (∃ n, Execution Buffered (xembed m) es (xembed n) ∧ h = z.ledger.heap n) ↔
      Execution Calls (q.ledger.heap m) es h := by
  simp_rw [tso_iff_sc inv path]
  exact (calls_word path).symm

/-- The detector does not reset on retirement. Even an undrained prefix
followed by a tentative offer cannot report a race. -/
theorem tso_drf (inv : At root q.site (q.ledger.heap m).bytes o) (path : Execution (Offer root) q es z)
    (mem : Execution Buffered (xembed m) es d) (last : Offer root z e y) (p : Policy) :
    detects p ((es.map Event.action).foldl record []) e.action = false := by
  obtain ⟨_, sc, _⟩ := tso_prefix inv path mem
  obtain ⟨_, ra, _⟩ := (ra_iff_sc inv path).mpr sc
  exact ra_drf inv path ra last p

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership
