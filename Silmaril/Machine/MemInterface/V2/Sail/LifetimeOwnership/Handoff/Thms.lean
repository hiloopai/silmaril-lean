module

public import Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff.Defs
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff

/-! # Transferring one freshly allocated byte by fork and join -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff

open _root_.SSA Nom
open Silmaril.X86.MemoryModel.Tso RaceUB
variable {g : Heap Nat} {h : Alloc.Heap} {a : Nat} {m : Mem}

/-- Insert the typed handoff at a cut of a larger pool. The other threads
need not have finished. Their IDs and the incoming allocator frame survive. -/
theorem inside (q : Cut (Val Nat)) (ok : Compatible g (q.ledger.heap m) a)
    (live : q.world.status 0 = .active) (newIds : ∀ j ∉ q.site.known, q.world.status j = .fresh)
    (here : q.site.pool.tree Thr.main = some (SSA.Tree.forget ((Std.prog1 (𝔸 := Nat)).den PUnit.unit)))
    (fresh : a ∉ q.site.known) (outside : a ∉ supp (𝔸 := Nat) q.site.pool) (unused : a ∉ q.ledger.retired) :
    ∃ j z n, Execution (Offer 0) q (word ⟨a, q.ledger.table.next⟩ j) z ∧
      Execution Protocol.step m ((word ⟨a, q.ledger.table.next⟩ j).map Event.action) n ∧
      z.ledger.heap n = result (q.ledger.heap m) ∧ z.world.status j = .joined ∧ z.world.status 0 = .finished ∧
      z.site.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) ∧ z.site.pool.thr.dom = q.site.pool.thr.dom :=
  Proofs.inside q ok live newIds here fresh outside unused

/-- Append the typed handoff to any feasible RA prefix ending at its entry tree.
Replay the whole word from the original source and restore the intermediate
frame. RA timestamp choices in the prefix may change. -/
theorem inside_word {start q : Cut (Val Nat)} {pre : List Event} {s : Protocol.RAState Nat}
    {src : MixedScheduler.Source (Val Nat)} {g : Heap Nat}
    (cert : RAModelBridge.Certified 0 src) (hf : FreshClock src)
    (ctrl : MixedScheduler.site src = start.site) (eq : SchedulerRA.agrees (start.ledger.heap m).bytes src.mem.heap)
    (prior : Execution (Offer 0) start pre q)
    (ra : Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (pre.map Event.action) s)
    (ok : Compatible g (q.ledger.heap (RA.finalMem s.bytes)) a)
    (live : q.world.status 0 = .active) (newIds : ∀ j ∉ q.site.known, q.world.status j = .fresh)
    (here : q.site.pool.tree Thr.main = some (SSA.Tree.forget ((Std.prog1 (𝔸 := Nat)).den PUnit.unit)))
    (fresh : a ∉ q.site.known) (unused : a ∉ q.ledger.retired) :
    ∃ j z v B d, let es := pre ++ word ⟨a, q.ledger.table.next⟩ j
      Execution (Offer 0) start es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial m)) (es.map Event.action) v ∧
      z.ledger.heap (RA.finalMem v.bytes) = result (q.ledger.heap (RA.finalMem s.bytes)) ∧
      Path 0 src (start.ledger.heap m) es B d (z.ledger.heap (RA.finalMem v.bytes)) ∧
      d.mem.heap = g ∧ d.pool.tree Thr.main = some (SSA.Tree.ret (.num 1)) ∧ d.pool.thr.dom = q.site.pool.thr.dom :=
  Proofs.inside_word cert hf ctrl eq prior ra ok live newIds here fresh unused

/-- Every permission path for this word gives the child's cell back at join.
The split cuts immediately before and after the join turn. -/
theorem join_permission {o r : MixedScheduler.Rights} {c : Cell} {j : Nat}
    (go : Execution MixedScheduler.Transfer o ((word c j).map Event.action) r) :
    ∃ u v, Execution MixedScheduler.Transfer o (((word c j).take 4).map Event.action) u ∧
      u c.addr = .thread j ∧ MixedScheduler.Transfer u (.sync 0 (.join j)) v ∧
      v c.addr = .thread 0 ∧ Execution MixedScheduler.Transfer v (((word c j).drop 5).map Event.action) r :=
  Proofs.join_permission go

/-- A complete word, a checked allocator path, one synchronized RA history
and a pinned exit returning 1 with precisely the original source frame. -/
theorem runs (ok : Compatible g h a) :
    ∃ j z B d s, let es := word ⟨a, h.table.next⟩ j
      Execution (Offer 0) (entry g h) es z ∧
      Execution Protocol.RAStep (Protocol.RAState.embed (RA.initial h.bytes)) (es.map Event.action) s ∧
      z.ledger.heap (RA.finalMem s.bytes) = result h ∧
      Path 0 (initial g) h es B d (result h) ∧ d.mem.heap = g ∧ d.pool.Done (.num 1) ∧
      (Std.model Nat).Mt.withSched.Exits (SSA.run (initial g).pool) g B (.num 1) g :=
  Proofs.runs ok

/-- Releasing the byte does not roll the generation counter back. -/
theorem retired (valid : h.table.Valid) : (result h).table.Dead h.table.next :=
  Proofs.retired valid

/-- The raw allocator can reuse the address after the handoff. The new
ticket works, while the old one stays stale. This call is outside the
continuous scheduler word and needs no new source name. -/
theorem reuse (ok : Compatible g h a) (b : Byte) :
    ∃ k, Calls (result h) (.alloc 0 ⟨a, h.table.next + 1⟩ b) k ∧
      Calls k (.read 0 ⟨a, h.table.next + 1⟩ b) k ∧
      k.check (Cell.mk a h.table.next).ticket .read 1 = .error (.ub .stale) :=
  Proofs.reuse ok b

/-- Source safety gives permissions at entry for all feasible prefixes.
The initial frame need only agree on bytes. -/
theorem ownership (eq : SchedulerRA.agrees h.bytes g) :
    ∃ o, RangeOwnership.At 0 (entry g h).site ((entry g h).ledger.heap h.bytes).bytes o := by
  rw [show (entry g h).ledger.heap h.bytes = h from Proofs.empty_mask h]
  exact RangeOwnership.of_certified (RAModelBridge.fork_join_total 0 g).certified eq

end Silmaril.Machine.MemInterface.V2.Sail.LifetimeOwnership.Handoff
