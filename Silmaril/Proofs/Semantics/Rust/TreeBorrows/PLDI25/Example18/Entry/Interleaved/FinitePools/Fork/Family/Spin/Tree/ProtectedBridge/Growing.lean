module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Fair.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Adapter.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.Append
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge.Handoff

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.Entry (RootWithAliases OwnersBelow)
open Example18.Entry.Scheduled (initial model)
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Fork
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin (Site Tables Cycling)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Entry (installed FrameTransport)
open Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (Programs Reborrow IncomingSite EntryBodies ChildBodies Phase)
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open PhaseScheduler (Model Slot)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (viewFor_state)

theorem growing_operations_in {m : Model} {site : Option Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs (runtime m site) borrow reads)
    (tables : site.elim True (fun loop => Tables (installed m loop) loop)) :
    OperationsFor m site (PositionedFrames (runtime m site) borrow reads) :=
  caller_operations (protected_caller programs) tables

theorem growing_operations {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue) :
    Operations m site (PositionedFrames (installed m site) borrow reads) :=
  growing_operations_in (installed_programs programs site)
    ⟨by simp [installed, Readers.Loop.install], by simp [installed, Readers.Loop.install], values⟩

theorem growing_adequacy {m : Model} {site : Site} {borrow : Reborrow} {reads : Sparse.Place → Prop}
    {fs : List Footprint} {plans : Plans} {t s : Pool}
    (programs : Programs m borrow reads) (values : m.scalarRel site.targetValue site.sourceValue)
    (policy : Policy m fs) (rel : GrowingRelated m site borrow reads fs plans t s)
    (safe : Finite.Safe (installed m site).sourceProgram s) :
    GrowingAdequacy m site borrow reads plans t s :=
  Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.adequacy_using (growing_operations programs values) policy rel safe

private theorem view_entry_pool (site : Option Site) (plans : Plans) (caller : Slot) (peers : List Thread) :
    viewFor site plans (pool caller peers) = pool caller (viewFor site plans (pool caller peers)).threads.tail := by
  have main : (viewFor site plans (pool caller peers)).threads[0]? = some caller.1 := by
    rw [viewFor, Family.mask_visible _ rfl]
    cases site with
    | none => rfl
    | some loop => exact (List.getElem?_set_ne (Nat.succ_ne_zero loop.peer)).trans rfl
  suffices same : (viewFor site plans (pool caller peers)).threads =
      caller.1 :: (viewFor site plans (pool caller peers)).threads.tail by
    generalize eq : viewFor site plans (pool caller peers) = masked at same ⊢
    have state : masked.state = caller.2 := eq ▸ viewFor_state site plans (pool caller peers)
    cases masked with
    | mk threads memory =>
      change memory = caller.2 at state
      subst memory
      exact congrArg (fun ts => (⟨ts, caller.2⟩ : Pool)) same
  cases found : (viewFor site plans (pool caller peers)).threads with
  | nil => simp [found] at main
  | cons thread tail =>
    have head : thread = caller.1 := Option.some.inj (by simpa only [found, List.getElem?_cons_zero] using main)
    rw [head]
    rfl

theorem growing_literal_related_in {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Option Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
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
    (peers : InitialPeersFor rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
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
      Policy m fs ∧ Programs m borrow reads ∧ RelatedFor m (PositionedFrames (runtime m site) borrow reads) site fs plans target source := by
  let target := pool (initial t loc old argFT argGT true) peersT
  let source := pool (initial s loc old argFS argGS false) peersS
  let loopT := installFor site programT true
  let loopS := installFor site programS false
  have installedF : EntryBodies loopT loopS argFT argFS := by
    cases site with
    | none => exact bodyF
    | some loop => simpa [loopT, loopS, installFor, Readers.Loop.install, Readers.Loop.Scoped.Protected.EntryBodies] using bodyF
  have installedH : ChildBodies loopT loopS borrow := by
    cases site with
    | none => exact bodyH
    | some loop => simpa [loopT, loopS, installFor, Readers.Loop.install, Readers.Loop.Scoped.Protected.ChildBodies] using bodyH
  have installedG : GCertificate loopT loopS argGT argGS reads allowed rel := by
    cases site with
    | none => exact bodyG
    | some loop =>
      rcases bodyG with flat | ⟨fnT, fnS, atT, atS, applyT, applyS⟩
      · exact .inl ⟨flat.installed, flat.related⟩
      · exact .inr ⟨fnT, fnS, atT, atS, applyT, applyS⟩
  -- The fixed-pool initializer receives only finite certificates at this view.
  -- Its loop parameters are unused in those constructors.
  have frames : FramesFor (Readers.Loop.Peers rel ⟨loc, old, 1⟩ .poison .poison) fs
      (viewFor site plans target) (viewFor site plans source) := by
    refine ⟨peers.frames.targetLength, peers.frames.sourceLength, ?_⟩
    intro j footprint found
    obtain ⟨a, b, atT, atS, code, pt, ps⟩ := peers.frames.atPeer found
    exact ⟨a, b, atT, atS, .finite code, pt, ps⟩
  have viewT := view_entry_pool site plans (initial t loc old argFT argGT true) peersT
  have viewS := view_entry_pool site plans (initial s loc old argFS argGS false) peersS
  rw [viewT, viewS] at frames
  obtain ⟨block, physicalPolicy, programs, caller⟩ :=
    Readers.Loop.Scoped.Protected.literal_related related wfT wfS rootT rootS publicByte bounds
      childSite installedF installedH installedG sites readApart stores otherBlocks zero frames
      (fun {_ _} found {_} mem => ⟨(publicPeers found mem).1, (publicPeers found mem).2.1⟩)
      (fun {_ _} found {_} mem => (publicPeers found mem).2.2.2) pairwise
  let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
  have policy : Policy m fs :=
    ⟨fun {_ _} found {_} mem => by
      have kept := physicalPolicy.permit found mem
      exact ⟨⟨kept.pointerBlock, kept.protectedBlock, kept.publicByte⟩, kept.callees⟩,
      physicalPolicy.disjoint⟩
  have basePrograms : Programs m borrow reads :=
    ⟨bodyF, bodyH, bodyG, readApart, fun p permitted => by
      obtain ⟨pointerBlock, protectedBlock, byte⟩ := programs.storeSite p permitted
      exact ⟨pointerBlock, protectedBlock, byte⟩, zero⟩
  rw [← viewT, ← viewS] at caller
  obtain ⟨a, b, atT, atS, _, position⟩ := caller
  have paired : Position (runtime m site) borrow reads
      (a, (viewFor site plans target).state) (b, (viewFor site plans source).state) := by
    rcases position with ⟨_, pre⟩ | ⟨phase, _⟩
    · exact .entry pre
    · exact .phase phase
  have main := (caller_at_view site plans target source).mp ⟨a, b, atT, atS, paired⟩
  refine ⟨block, policy, basePrograms, assemble_initial peers main ?_ ?_⟩
  · exact fun found mem => (publicPeers found mem).2.2.1
  · intro j fp p found mem value byte
    change t.heap p.location = some value at byte
    have initialByte := related.heap p.location (by rw [byte]; rfl)
    exact (initialByte.resolve_right (publicPeers found mem).2.1) value byte

theorem growing_literal_related {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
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
    (peers : InitialPeers rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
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
      Policy m fs ∧ Programs m borrow reads ∧ GrowingRelated m site borrow reads fs plans target source :=
  growing_literal_related_in related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
    sites readApart stores otherBlocks zero peers publicPeers pairwise

theorem growing_literal_adequacy {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {heapView : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {borrow : Reborrow}
    {site : Site} {argFT argFS argGT argGS : Source.Result}
    {fs : List Footprint} {plans : Plans} {peersT peersS : List Thread}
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
    (peers : InitialPeers rel site fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (publicPeers : ∀ {j : Nat} {footprint : Footprint}, fs[j]? = some footprint →
      ∀ {p : Sparse.Place}, p ∈ footprint →
        p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ p.location.1 ≠ borrow.location.1 ∧
          ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1)
    (values : rel site.targetValue site.sourceValue)
    (safe : Finite.Safe (Readers.Loop.install programS site.place site.sourceValue)
      (pool (initial s loc old argFS argGS false) peersS)) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      GrowingAdequacy m site borrow reads plans target source := by
  obtain ⟨block, policy, programs, initialRel⟩ :=
    growing_literal_related related wfT wfS rootT rootS publicByte bounds childSite bodyF bodyH bodyG
      sites readApart stores otherBlocks zero peers publicPeers pairwise
  exact ⟨block, growing_adequacy programs values policy initialRel safe⟩
end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.ProtectedBridge
