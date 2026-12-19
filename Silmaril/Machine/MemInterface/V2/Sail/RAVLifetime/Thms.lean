module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Observations
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Laws
public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Native
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Bridge
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Checked
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Clocks
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RAVLifetime.Return

/-!
# Two dynamic workers on Sail and Neel Krishnaswami’s current non-atomic RAV machine

See the [guide](../../../../../../docs/ssa/guides/sail-rav-lifetimes.md) for the
precise observation domain, provenance and an executable proof client.
-/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime

open _root_.SSA (Val)
open _root_.SSA.RAGhostFree (target)
open _root_.SSA.RAV (Views)
open LifetimeOwnership RaceUB
open Silmaril.X86.MemoryModel.Tso (Byte Execution xembed)
open SchedulerRA (value)

variable {V : View} {g u : History} {a b i j n : Nat} {h k : Alloc.Heap} {es : List Event}
  {z : Data} {τ : Pool (Val Nat)} {v : Byte} {x : Val Nat}

/-- Native safety constrains every raw exit, independently of any word, binder choice or layout. -/
theorem returns {B : Finset Nat}
    (go : SSA.RAV.RPoolExits (SSA.RAV.mach Nat) (target program, Views.init V) g B x u) : x = .num 1 :=
  Proofs.returns go

theorem fresh_initial : Fresh (initial V g) a ↔ a ∉ SSA.Nom.supp V ∧ a ∉ SSA.Nom.supp g :=
  Proofs.fresh_initial

/-- Child IDs can always avoid the complete initial support and both byte addresses. -/
theorem names_exist (ha : Fresh (initial V g) a) (hb : Fresh (initial V g) b)
    (pos : 0 < a) (next : 0 < b) (ne : a ≠ b) : ∃ i j, Names (initial V g) a b i j :=
  Proofs.names_exist ha hb pos next ne

/-- Just before joining the second child, a direct probe at the parent's view
faults for every choice of timestamps. The program itself is waiting to join. -/
theorem waiting_read {s before : Data} {c : Cell} {j : Nat} (nz : j ≠ 0)
    (pre : Execution Reply s ((transfer c j 1).take 4) before) :
    (SSA.RAV.mach Nat).step ⟨.read, (c.addr, before.view 0)⟩ before.mem = none :=
  Proofs.waiting_read nz pre

/-- At the transfer join the same separated part is current for the child before and the parent after. -/
theorem give_back {s before after : Data} {c : Cell} {j : Nat} (nz : j ≠ 0)
    (pre : Execution Reply s ((transfer c j 1).take 4) before)
    (join : Reply before (.sync 0 (.join j)) after) :
    ∃ p, SSA.SepAlg.Join p s.mem before.mem ∧ after.mem = before.mem ∧
      (SSA.RAV.erase p).val c.addr = some (value 1) ∧
      SSA.RAV.Cur (before.view j) p ∧ SSA.RAV.Cur (after.view 0) p :=
  Proofs.give_back nz pre join

/-- Precisely the possible replies and clock endpoints. -/
theorem replies_iff (names : Names (initial V g) a b i j) (d : Byte) :
    Execution Reply (initial V g) (word a b n i j d) z ↔
      d = 1 ∧ ∃ x k l : Time, k.val < l.val ∧ z = initial ((V.set a x).set b l) g :=
  Proofs.replies_iff names d

/-- The pending nodes of the erased designated program consume this entire word. -/
theorem runs_iff (names : Names (initial V g) a b i j) :
    (∃ σ, Runs (target program) (initial V g) (word a b n i j v) σ z ∧ σ.Done (value v)) ↔
      v = 1 ∧ ∃ p r w : Time, r.val < w.val ∧ z = initial ((V.set a p).set b w) g :=
  Proofs.runs_iff names

/-- Recover the same pool, views and memory from arbitrary raw steps on this ordered binder list. -/
theorem recover (names : Names (initial V g) a b i j)
    (raw : Execution Step ((target program, Views.init V), g)
      (binders (word a b n i j 1)) ((τ, z.views), z.mem)) :
    Runs (target program) (initial V g) (word a b n i j 1) τ z ∧ τ.Done (.num 1) :=
  Proofs.recover names raw

/-- All typed results and history endpoints on the ten-step binder list. -/
theorem observed_iff (names : Names (initial V g) a b i j) :
    Observed V g (binders (word a b n i j 1)) x u ↔ x = .num 1 ∧ u = g :=
  Proofs.observed_iff names

/-- Generate offers for the given fresh names and characterize every successful Sail load and endpoint. -/
theorem checked_iff (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) (v : Byte) :
    Checked g h (word a b h.table.next i j v) k ↔ v = 1 ∧ k = Handoff.result (Handoff.result h) :=
  Proofs.checked_iff ha hb names v

/-- Lift and reflect finite observations. The two generations remain spent and the passive history survives. -/
theorem correspondence (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) :
    (Checked g h (word a b h.table.next i j v) k ∧ u = g) ↔
      (Observed V g (binders (word a b h.table.next i j v)) (value v) u ∧
        k = Handoff.result (Handoff.result h)) :=
  Proofs.correspondence ha hb names

/-- A raw prefix need not come with a completed execution. Choosing the Sail
cut determines which finish acknowledgements to insert at that RAV endpoint. -/
theorem prefix_iff_coupled
    (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j)
    (pre : es <+: Workers.word a b h.table.next i j) :
    Execution Step ((target program, Views.init V), g) (binders es) ((τ, z.views), z.mem) ↔
      ∃ q k, Coupled (Workers.entry (SSA.RAV.erase g) h) h (target program) (initial V g) es q k τ z :=
  Proofs.prefix_iff_coupled ha hb names pre

/-- Every raw execution on these binders couples at every cut to checked Sail calls.
The RAV pool, views and memory are the given endpoint in both directions. -/
theorem raw_iff_coupled (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) :
    Execution Step ((target program, Views.init V), g)
      (binders (Workers.word a b h.table.next i j)) ((τ, z.views), z.mem) ↔
    ∃ q, Coupled (Workers.entry (SSA.RAV.erase g) h) h (target program) (initial V g)
      (Workers.word a b h.table.next i j) q (Handoff.result (Handoff.result h)) τ z :=
  Proofs.raw_iff_coupled ha hb names

/-- Lift a successful checked word at its exact reply and allocator endpoint,
or reflect a paired run back to checked Sail. -/
theorem checked_iff_coupled (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j) :
    Checked g h (word a b h.table.next i j v) k ↔
      ∃ q σ d, Coupled (Workers.entry (SSA.RAV.erase g) h) h (target program) (initial V g)
        (word a b h.table.next i j v) q k σ d ∧ σ.Done (value v) :=
  Proofs.checked_iff_coupled ha hb names

/-- Neither generation can pass a subsequent live-ticket check. -/
theorem spent (ha : Handoff.Compatible (SSA.RAV.erase g) h a)
    (hb : Handoff.Compatible (SSA.RAV.erase g) h b) (names : Names (initial V g) a b i j)
    (go : Checked g h (word a b h.table.next i j v) k) :
    k.table.Dead h.table.next ∧ k.table.Dead (h.table.next + 1) :=
  Proofs.spent ha hb names go

/-- Synchronized Sail RA at the checked allocator endpoint, using the existing worker certificate. -/
theorem backing_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ z s, Execution (Offer 0) (Workers.entry (SSA.RAV.erase g) h) es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      k = z.ledger.heap (RA.finalMem s.bytes)) ↔ Checked g h es k :=
  Proofs.backing_iff eq

/-- Buffered Sail at drained endpoints with the same retirement mask. -/
theorem drained_iff (eq : SchedulerRA.agrees h.bytes (SSA.RAV.erase g)) :
    (∃ z m, Execution (Offer 0) (Workers.entry (SSA.RAV.erase g) h) es z ∧
      Execution Buffered (xembed h.bytes) es (xembed m) ∧ k = z.ledger.heap m) ↔ Checked g h es k :=
  Proofs.drained_iff eq

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime
