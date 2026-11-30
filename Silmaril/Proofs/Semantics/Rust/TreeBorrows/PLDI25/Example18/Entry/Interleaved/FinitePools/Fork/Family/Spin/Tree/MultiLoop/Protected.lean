module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Projection
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Simulation

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge (PositionedFrames growing_literal_related growing_operations)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Programs Reborrow IncomingSite EntryBodies ChildBodies)
open PhaseScheduler (Model Slot)

private theorem park_entry (loops : Layout) (caller : Slot) (peers : List Thread) :
    park loops (pool caller peers) = pool caller (park loops (pool caller peers)).threads.tail := by
  have main : (park loops (pool caller peers)).threads[0]? = some caller.1 :=
    (visible_at (loops := loops) (p := pool caller peers) (i := 0) True.intro).trans rfl
  suffices same : (park loops (pool caller peers)).threads =
      caller.1 :: (park loops (pool caller peers)).threads.tail by
    exact congrArg (fun ts => (⟨ts, caller.2⟩ : Pool)) same
  cases found : (park loops (pool caller peers)).threads with
  | nil => simp [found] at main
  | cons thread tail =>
    have head : thread = caller.1 := Option.some.inj (by simpa only [found, List.getElem?_cons_zero] using main)
    rw [head]
    rfl

theorem protected_literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {primary : Spin.Site} {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeers rel primary fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Policy m fs ∧ Programs m borrow reads ∧
        Spin.Tree.MultiLoop.Related m primary loops (PositionedFrames (installed m primary) borrow reads) fs plans target source := by
  have targetView := park_entry loops (initial t loc old argFT argGT true) peersT
  have sourceView := park_entry loops (initial s loc old argFS argGS false) peersS
  rw [targetView, sourceView] at peers
  obtain ⟨block, policy, programs, linked⟩ :=
    growing_literal_related related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
      sites readApart stores otherBlocks zero peers publicPeers pairwise
  rw [← targetView, ← sourceView] at linked
  exact ⟨block, policy, programs, Nat.succ_le_succ targetBound, Nat.succ_le_succ sourceBound, linked, cycles⟩

theorem protected_literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {primary : Spin.Site} {loops : Layout} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Spin.Tree.Plans} {peersT peersS : List Thread}
    (related : StateRel rel heapView owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (childSite : IncomingSite borrow heapView owners loc allowed t s)
    (bodyF : EntryBodies programT programS argFT argFS)
    (bodyH : ChildBodies programT programS borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads heapView owners loc t s)
    (readApart : ∀ p, reads p → p.location.1 ≠ borrow.location.1)
    (stores : ∀ p, allowed p → Callee.PublicStore heapView owners loc t s p)
    (otherBlocks : ∀ p, allowed p → p.location.1 ≠ loc.1)
    (zero : rel (.integer 0) (.integer 0))
    (peers : Spin.Tree.InitialPeers rel primary fs plans
      (park loops (pool (initial t loc old argFT argGT true) peersT))
      (park loops (pool (initial s loc old argFS argGS false) peersS)))
    (cycles : Loops loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (separate : loops.at primary.peer = none)
    (tables : ∀ {j loop}, loops.at j = some loop →
      Readers.Loop.install programT primary.place primary.targetValue loop.name = some (loop.fn loop.targetValue) ∧
      Readers.Loop.install programS primary.place primary.sourceValue loop.name = some (loop.fn loop.sourceValue) ∧
      rel loop.targetValue loop.sourceValue)
    (values : rel primary.targetValue primary.sourceValue)
    (safe : Finite.Safe (Readers.Loop.install programS primary.place primary.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Adequacy m primary loops (PositionedFrames (installed m primary) borrow reads) plans target source := by
  obtain ⟨block, policy, programs, linked⟩ :=
    protected_literal_related related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
      sites readApart stores otherBlocks zero peers cycles targetBound sourceBound publicPeers pairwise
  exact ⟨block, adequacy_for (growing_operations programs values)
    ⟨fun found => (tables found).1, fun found => (tables found).2.1, fun found => (tables found).2.2⟩
    separate policy linked safe⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop
