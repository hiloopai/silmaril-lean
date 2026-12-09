module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.CPS
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (CallerFrames EntryPosition)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site park)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away EntryBodies PhaseUsing)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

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
    (incomingCycles : InitialSlots loops fs plans
      (pool (initial t loc old argFT argGT true) peersT)
      (pool (initial s loc old argFS argGS false) peersS))
    (targetBound : loops.length ≤ peersT.length) (sourceBound : loops.length ≤ peersS.length)
    (publicCycles : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint,
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p)
    (apart : ∀ {j k : Nat} {loop : Site} {fp : Footprint}, loops.at j = some loop → fs[k]? = some fp →
      ∀ {p q : Sparse.Place}, p ∈ loop.footprint → q ∈ fp → p.location.1 ≠ q.location.1)
    (loopDisjoint : ∀ {j k left right}, loops.at j = some left → loops.at k = some right →
      j ≠ k → ∀ {p q : Sparse.Place}, p ∈ left.footprint → q ∈ right.footprint → p.location.1 ≠ q.location.1)
    (publicPeers : ∀ {j : Nat} {fp : Footprint} {p : Sparse.Place}, fs[j]? = some fp → p ∈ fp →
      p.location.1 ≠ loc.1 ∧ ¬ heapView.privateAt owners p.location ∧ Away plan p ∧
        ∀ q, allowed q → p.location.1 ≠ q.location.1)
    (pairwise : ∀ {i j : Nat} {left right : Footprint}, fs[i]? = some left → fs[j]? = some right →
      i ≠ j → ∀ {p q : Sparse.Place}, p ∈ left → q ∈ right → p.location.1 ≠ q.location.1) :
    ∃ block,
      let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
      let target := pool (initial t loc old argFT argGT true) peersT
      let source := pool (initial s loc old argFS argGS false) peersS
      Footprints m loops fs ∧ ScopePrograms m plan reads ∧ (∀ p, m.allowed p → Separate m p) ∧
        Related m loops (CallerFrames m (EntryPosition m (PhaseUsing m plan reads (pending m))) (Away plan))
          fs plans target source ∧
        (∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, Away plan p) := by
  obtain ⟨block, fresh, ordinary, scopes, storesSeparate, tree⟩ :=
    Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.CPS.literal_parked_using pending related wfT wfS rootT rootS publicByte bounds incoming distinct
      bodyF helpers sites readApart stores otherBlocks peers publicPeers pairwise
  let m := model programT programS allowed rel Eq heapView owners s loc old block argFT argFS argGT argGS
  have loopSeparate {j loop} (found : loops.at j = some loop) (p : Sparse.Place) (member : p ∈ loop.footprint) :
      Separate m p := by
    obtain ⟨outside, publicByte, _⟩ := publicCycles found p member
    have permit := (incomingCycles.atSlot found).2.2.2.2 p member
    have allocated : (s.heap p.location).isSome = true := Option.isSome_iff_exists.mpr permit.allocated
    have pointer := Nat.ne_of_lt (fresh.above p.location allocated)
    exact ⟨pointer, outside, Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Client.entry_public pointer outside publicByte⟩
  refine ⟨block, ⟨ordinary, loopSeparate, apart, loopDisjoint⟩, scopes, storesSeparate,
    ⟨Nat.succ_le_succ targetBound, Nat.succ_le_succ sourceBound, tree, ⟨?_⟩⟩,
    fun found place member => (publicCycles found place member).2.2⟩
  intro j loop found
  obtain ⟨placeholder, noPlan, phase, permitsT, permitsS⟩ := incomingCycles.atSlot found
  refine ⟨placeholder, noPlan, phase, ⟨permitsT, permitsS, ?_⟩⟩
  intro p member v atByte
  change t.heap p.location = some v at atByte
  exact (related.heap p.location (by rw [atByte]; rfl)).resolve_right
    (publicCycles found p member).2.1 v atByte

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
