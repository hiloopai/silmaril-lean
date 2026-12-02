module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Selection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Projection

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.CPS

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Allocation (FreshBlock)
open Example18.Entry.Scheduled (initial model)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (Caller CallerFrames EntryPosition)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (caller_of_replay)
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate GCertificateAt)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open PhaseScheduler (Model Slot)

private theorem view_entry (loops : Layout) (plans : Spin.Tree.Plans) (caller : Slot) (peers : List Thread) :
    view loops plans (pool caller peers) = pool caller (view loops plans (pool caller peers)).threads.tail := by
  have main : (view loops plans (pool caller peers)).threads[0]? = some caller.1 :=
    (view_main loops plans (pool caller peers)).trans rfl
  suffices same : (view loops plans (pool caller peers)).threads =
      caller.1 :: (view loops plans (pool caller peers)).threads.tail by
    exact congrArg (fun ts => (⟨ts, caller.2⟩ : Pool)) same
  cases found : (view loops plans (pool caller peers)).threads with
  | nil => simp [found] at main
  | cons head tail =>
    have eq : head = caller.1 := Option.some.inj (by simpa only [found, List.getElem?_cons_zero] using main)
    rw [eq]
    rfl

theorem callerAt {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop} {depth : Bool}
    (programs : ProgramsAt m plan reads depth) : Caller m (PhaseAt m plan reads depth) (Away plan) :=
  caller_of_replay (physical_callerAt programs) (fun phase => Growing.phase_replay_in_stateAt programs phase _)

theorem literal_parked_using {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (pending : Model → Source.Expr → Source.Expr → Prop)
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      FreshBlock s.heap block ∧ Policy m fs ∧ ScopePrograms m plan reads ∧
        (∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p) ∧
        Spin.Tree.RelatedFor m (CallerFrames m (EntryPosition m (PhaseUsing m plan reads (pending m))) (Away plan))
          none fs plans (park loops target) (park loops source) := by
  let target := pool (initial t loc old argFT argGT true) peersT
  let source := pool (initial s loc old argFS argGS false) peersS
  have viewT : view loops plans target = pool (initial t loc old argFT argGT true) (view loops plans target).threads.tail :=
    view_entry loops plans _ _
  have viewS : view loops plans source = pool (initial s loc old argFS argGS false) (view loops plans source).threads.tail :=
    view_entry loops plans _ _
  -- The caller initializer sees the parked peer frames.
  have frames : FramesFor (Readers.Loop.Peers rel ⟨loc, old, 1⟩ .poison .poison) fs
      (view loops plans target) (view loops plans source) := by
    refine ⟨peers.frames.targetLength, peers.frames.sourceLength, ?_⟩
    intro j footprint atFootprint
    obtain ⟨a, b, atT, atS, peer, pt, ps⟩ := peers.frames.atPeer atFootprint
    exact ⟨a, b, atT, atS, .finite peer, pt, ps⟩
  rw [viewT, viewS] at frames
  obtain ⟨block, fresh, policy, scopes, separate, _, _, preT, preS, held⟩ :=
    literal_ready_using_fresh related wfT wfS rootT rootS publicByte bounds incoming
      distinct bodyF helpers sites readApart stores otherBlocks frames
      (fun {_ _} found {_} member => ⟨(publicPeers found member).1, (publicPeers found member).2.1⟩)
      (fun {_ _} found {_} member => (publicPeers found member).2.2.2) pairwise
  let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
  have atPark : Caller.At (EntryPosition m (PhaseUsing m plan reads (pending m))) (park loops target) (park loops source) :=
    ⟨_, _, (visible_at (loops := loops) (i := 0) True.intro).trans rfl,
      (visible_at (loops := loops) (i := 0) True.intro).trans rfl, .entry (.pair preT preS (.inl (.dispatch held)))⟩
  refine ⟨block, fresh, policy, scopes, separate,
    Spin.Tree.assemble_initial (m := m) (site := none) peers atPark (fun found mem => (publicPeers found mem).2.2.1) ?_⟩
  intro j fp p found member
  intro v atByte
  change t.heap p.location = some v at atByte
  exact (related.heap p.location (by rw [atByte]; rfl)).resolve_right
    (publicPeers found member).2.1 v atByte

theorem literal_related_using {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (pending : Model → Source.Expr → Source.Expr → Prop)
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ ScopePrograms m plan reads ∧ (∀ p, m.allowed p → PhaseScheduler.Peer.Separate m p) ∧
        Spin.Tree.MultiLoop.Related m loops (CallerFrames m (EntryPosition m (PhaseUsing m plan reads (pending m))) (Away plan))
          fs plans target source := by
  obtain ⟨block, _, policy, scopes, separate, tree⟩ :=
    literal_parked_using pending related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers
      sites readApart stores otherBlocks peers publicPeers pairwise
  exact ⟨block, policy, scopes, separate,
    ⟨Nat.succ_le_succ targetBound, Nat.succ_le_succ sourceBound, tree, cycles⟩⟩

theorem literal_relatedAt {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite} {depth : Bool}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : GCertificateAt programT programS argGT argGS reads allowed rel depth)
    (childG : depth = true → Callee.Read.ChildCertificate programT programS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ ProgramsAt m plan reads depth ∧
        Spin.Tree.MultiLoop.Related m loops (CallerFrames m (EntryPosition m (PhaseAt m plan reads depth)) (Away plan))
          fs plans target source := by
  obtain ⟨block, policy, scopes, separate, linked⟩ :=
    literal_related_using (fun m => Readers.Loop.Scoped.AtGAt m reads depth)
      related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers sites readApart stores otherBlocks
      peers cycles targetBound sourceBound publicPeers pairwise
  exact ⟨block, policy, ⟨scopes.f, scopes.helpers, bodyG, childG, scopes.readSite, separate, zero⟩, linked⟩

theorem adequacyAt {m : Model} {loops : Layout} {plan : List ScopeSite} {depth : Bool} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (programs : ProgramsAt m plan reads depth)
    (tables : Tables m loops) (policy : Policy m fs)
    (related : Spin.Tree.MultiLoop.Related m loops (CallerFrames m (EntryPosition m (PhaseAt m plan reads depth)) (Away plan))
      fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) :
    Adequacy m loops (CallerFrames m (EntryPosition m (PhaseAt m plan reads depth)) (Away plan)) plans t s :=
  caller_adequacy (Spin.Tree.caller_with_entry (callerAt programs)) tables policy related safe

theorem literal_adequacyAt {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite} {depth : Bool}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : GCertificateAt programT programS argGT argGS reads allowed rel depth)
    (childG : depth = true → Callee.Read.ChildCertificate programT programS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (tables : ∀ {j loop}, loops.at j = some loop →
      programT loop.name = some (loop.fn true) ∧
      programS loop.name = some (loop.fn false) ∧ loop.Certified rel)
    (safe : Finite.Safe programS (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m loops (CallerFrames m (EntryPosition m (PhaseAt m plan reads depth)) (Away plan)) plans target source := by
  obtain ⟨block, policy, programs, linked⟩ :=
    literal_relatedAt related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG childG
      sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise
  exact ⟨block, adequacyAt programs
    ⟨fun found => (tables found).1, fun found => (tables found).2.1, fun found => (tables found).2.2⟩
    policy linked safe⟩

theorem literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ Programs m plan reads ∧
        Spin.Tree.MultiLoop.Related m loops (CallerFrames m (EntryPosition m (Phase m plan reads)) (Away plan))
          fs plans target source :=
  literal_relatedAt related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG
    (fun impossible => Bool.noConfusion impossible) sites readApart stores otherBlocks zero peers cycles
    targetBound sourceBound publicPeers pairwise

theorem adequacy {m : Model} {loops : Layout} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {t s : Pool}
    (programs : Programs m plan reads)
    (tables : Tables m loops) (policy : Policy m fs)
    (related : Spin.Tree.MultiLoop.Related m loops (CallerFrames m (EntryPosition m (Phase m plan reads)) (Away plan))
      fs plans t s)
    (safe : Finite.Safe m.sourceProgram s) :
    Adequacy m loops (CallerFrames m (EntryPosition m (Phase m plan reads)) (Away plan)) plans t s :=
  adequacyAt programs tables policy related safe

theorem literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow heapView owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block))
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Readers.Loop.Scoped.Protected.Nested.HelperBodies programT programS node.helper node.borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s) (readApart : ∀ p, reads p → Away plan p)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeersFor rel none fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (tables : ∀ {j loop}, loops.at j = some loop →
      programT loop.name = some (loop.fn true) ∧
      programS loop.name = some (loop.fn false) ∧ loop.Certified rel)
    (safe : Finite.Safe programS (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m loops (CallerFrames m (EntryPosition m (Phase m plan reads)) (Away plan)) plans target source :=
  literal_adequacyAt related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG
    (fun impossible => Bool.noConfusion impossible) sites readApart stores otherBlocks zero peers cycles
    targetBound sourceBound publicPeers pairwise tables safe

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.CPS
