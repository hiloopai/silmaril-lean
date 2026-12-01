module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Open
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Caller
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Ready)
open Callee.Read.Scoped (closed)
open Callee.Read.Scoped.Protected (ParentMemory)
open Callee.Read.Scoped.Protected.Nested (Scope freshScope acquiredState)
open Callee.Read.Scoped.Protected.Stack (Held unwindState)
open Entry.Scheduled.Read (PublicRead)
open PhaseScheduler (Model)
open PhaseScheduler.Peer (Separate)
open OpenCall (overwrite)

theorem initial_frame {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {t s : Sparse.State}
    (ready : Ready m reads t s) (bounds : OwnersBelow m.owners s.nextTag)
    (sites : ∀ node ∈ plan, node.site.Admitted m t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block)) : Frame m plan reads [] plan t s :=
  ⟨.nil ready.held.world ready.held.targetWF bounds, ready, sites, distinct, by simp [Callee.Read.Scoped.Protected.Stack.Away],
    fun _ member => member, by simp⟩

private theorem unwind_heap (scopes : List Scope) (s : Sparse.State) :
    (unwindState s scopes).heap = s.heap := by
  induction scopes generalizing s with
  | nil => rfl
  | cons top tail ih => exact ih (closed s top.call)

private theorem unwind_blocks (scopes : List Scope) (s : Sparse.State) :
    (unwindState s scopes).blocks = s.blocks := by
  induction scopes generalizing s with
  | nil => rfl
  | cons top tail ih => exact ih (closed s top.call)

private theorem unwind_calls (scopes : List Scope) {a b : Sparse.State} (same : a.calls = b.calls) :
    (unwindState a scopes).calls = (unwindState b scopes).calls := by
  induction scopes generalizing a b with
  | nil => exact same
  | cons top tail ih =>
    exact ih (a := closed a top.call) (b := closed b top.call)
      (congrArg (List.filter (· != top.call)) same)

private theorem unwind_write (scopes : List Scope) (s : Sparse.State) (loc : Location) (v : Sparse.Scalar) :
    unwindState (overwrite s loc v) scopes = overwrite (unwindState s scopes) loc v := by
  induction scopes generalizing s with
  | nil => rfl
  | cons top tail ih => exact ih (closed s top.call)

private theorem roundtrip_calls {s : Sparse.State} (wf : Source.StateWF s) (node : ScopeSite) :
    (closed (acquiredState (node.site.fresh s) s) s.nextCall).calls = s.calls := by
  have keep : s.calls.filter (· != s.nextCall) = s.calls :=
    List.filter_eq_self.mpr (fun c member => by simpa using Nat.ne_of_lt (wf.metadata.callsFresh c member))
  simp [closed, acquiredState, Callee.Read.Scoped.Protected.Stack.Reborrow.fresh, freshScope, initCall, retagRoot, keep]

private theorem restored_read {m : Model} {t s t' s' : Sparse.State} {p : Sparse.Place}
    (read : PublicRead m.view m.owners m.loc t s p)
    (heapT : t'.heap = t.heap) (heapS : s'.heap = s.heap)
    (callsT : t'.calls = t.calls) (callsS : s'.calls = s.calls)
    (treeT : t'.blocks p.location.1 = t.blocks p.location.1)
    (treeS : s'.blocks p.location.1 = s.blocks p.location.1) :
    PublicRead m.view m.owners m.loc t' s' p := by
  let store := read.store
  obtain ⟨a, atT, fixedT⟩ := store.treeT
  obtain ⟨b, atS, fixedS⟩ := store.treeS
  exact ⟨⟨store.size, store.outside, store.writable, heapT.symm ▸ store.allocatedT, heapS.symm ▸ store.allocatedS,
    ⟨a, treeT.trans atT, callsT.symm ▸ fixedT⟩, ⟨b, treeS.trans atS, callsS.symm ▸ fixedS⟩⟩, read.separate⟩

theorem after_retag {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {scopes : List Scope}
    {node : ScopeSite} {todo : List ScopeSite} {t s : Sparse.State} (readSite : ∀ p, reads p → Away plan p)
    (before : Frame m plan reads scopes (node :: todo) t s)
    (held : Held m (node.site.fresh s :: scopes)
      (acquiredState (node.site.fresh s) t) (acquiredState (node.site.fresh s) s)) :
    Frame m plan reads (node.site.fresh s :: scopes) todo
      (acquiredState (node.site.fresh s) t) (acquiredState (node.site.fresh s) s) := by
  let top := node.site.fresh s
  let newT := unwindState (acquiredState top t) (top :: scopes)
  let newS := unwindState (acquiredState top s) (top :: scopes)
  let oldT := unwindState t scopes
  let oldS := unwindState s scopes
  have headSite := before.sites node (by simp)
  have headIn := before.upcoming node (by simp)
  have distinct := List.pairwise_cons.mp before.distinct
  have heap (state : Sparse.State) : (unwindState (acquiredState top state) (top :: scopes)).heap =
      (unwindState state scopes).heap := by
    rw [unwind_heap, unwind_heap]
    rfl
  have tree (state : Sparse.State) (b : Block) (apart : b ≠ node.block) :
      (unwindState (acquiredState top state) (top :: scopes)).blocks b = (unwindState state scopes).blocks b := by
    rw [unwind_blocks, unwind_blocks]
    change b ≠ top.location.1 at apart
    simp [acquiredState, initCall, retagRoot, replaceBlock, apart]
  have calls (state : Sparse.State) (wf : Source.StateWF state) (same : s.nextCall = state.nextCall) :
      (unwindState (acquiredState top state) (top :: scopes)).calls = (unwindState state scopes).calls := by
    change (unwindState (closed (acquiredState top state) top.call) scopes).calls = _
    apply unwind_calls
    have eq : (closed (acquiredState top state) top.call).calls =
        (closed (acquiredState (node.site.fresh state) state) state.nextCall).calls := by
      simp [top, acquiredState, Callee.Read.Scoped.Protected.Stack.Reborrow.fresh, freshScope, initCall, retagRoot, closed, same]
    exact eq.trans (roundtrip_calls wf node)
  have keep (state : Sparse.State) : ParentMemory m (unwindState state scopes)
      (unwindState (acquiredState top state) (top :: scopes)) :=
    ⟨tree state _ headSite.referent.symm, tree state _ headSite.cell.symm, fun off => congrFun (heap state) _⟩
  obtain ⟨_, _, world, wf, _, _⟩ := Callee.Read.Scoped.Protected.Stack.unwind held (.val []) (.val [])
  have beforeWorld := Callee.Read.Scoped.Protected.Stack.world before.held
  have readAfter p hp (read : PublicRead m.view m.owners m.loc oldT oldS p) :
      PublicRead m.view m.owners m.loc newT newS p :=
    restored_read read (heap t) (heap s)
      (calls t (Callee.Read.Scoped.Protected.Stack.target_wf before.held) beforeWorld.framed.related.nextCall)
      (calls s beforeWorld.framed.wf rfl)
      (tree t _ (readSite p hp node headIn)) (tree s _ (readSite p hp node headIn))
  refine ⟨held, ⟨Callee.Read.Scoped.Protected.resume_reserved before.ready.held world wf (keep t) (keep s),
    fun p hp => readAfter p hp (before.ready.f p hp), fun p hp => readAfter p hp (before.ready.g p hp)⟩,
    ?_, distinct.2, ?_, ?_, ?_⟩
  · intro n hn
    have ready := before.sites n (List.mem_cons_of_mem _ hn)
    have opened : n.site.Admitted m (initCall t) (initCall s) :=
      ⟨ready.referent, ready.cell, ready.publicByte, ready.allocated, ready.target,
        ready.source, ready.tag, ready.otherStores⟩
    exact Callee.Read.Scoped.Protected.Nested.site_retag opened (distinct.1 n hn)
  · intro n hn scope member
    rcases List.mem_cons.mp member with rfl | older
    · exact distinct.1 n hn
    · exact before.fresh n (List.mem_cons_of_mem _ hn) scope older
  · exact fun n hn => before.upcoming n (List.mem_cons_of_mem _ hn)
  · intro scope member
    rcases List.mem_cons.mp member with rfl | older
    · exact ⟨node, headIn, rfl⟩
    · exact before.opened scope older

theorem after_close {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {top : Scope}
    {scopes : List Scope} {t s : Sparse.State} (before : Frame m plan reads (top :: scopes) [] t s)
    (held : Held m scopes (closed t top.call) (closed s top.call)) :
    Frame m plan reads scopes [] (closed t top.call) (closed s top.call) :=
  ⟨held, before.ready, by simp, .nil, by simp, by simp,
    fun scope member => before.opened scope (List.mem_cons_of_mem _ member)⟩

theorem overwrite_frame {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {scopes : List Scope}
    {todo : List ScopeSite} {t s : Sparse.State} {p : Sparse.Place} {v w oldT oldS : Sparse.Scalar}
    (before : Frame m plan reads scopes todo t s) (sep : Separate m p) (apart : Away plan p)
    (values : m.scalarRel v w) (atT : t.heap p.location = some oldT) (atS : s.heap p.location = some oldS) :
    Frame m plan reads scopes todo (overwrite t p.location v) (overwrite s p.location w) := by
  have site : Callee.Read.Scoped.Protected.Stack.PeerSite m scopes p := by
    refine ⟨sep, ?_⟩
    intro scope member
    obtain ⟨node, found, block⟩ := before.opened scope member
    exact block.symm ▸ apart node found
  have snapT : (unwindState t scopes).heap p.location = some oldT := by rwa [unwind_heap]
  have snapS : (unwindState s scopes).heap p.location = some oldS := by rwa [unwind_heap]
  refine ⟨Callee.Read.Scoped.Protected.Stack.overwrite_held before.held site values atT atS, ?_, ?_,
    before.distinct, before.fresh, before.upcoming, before.opened⟩
  · rw [unwind_write, unwind_write]
    exact Readers.overwrite_reserved_sites sep values snapT snapS before.ready
  · intro node member
    have pending := before.sites node member
    exact { pending with allocated := (OpenCall.overwrite_domain atS w node.site.location).trans pending.allocated }

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
