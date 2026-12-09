module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Frames
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Caller
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Peer
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork (Split splitFootprints)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site Cycling Tables)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model Slot)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Adapter (physicalRank)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Keeps)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (overwrite)

/-- A paired overwrite renews stable permits and the public scalar relation, including at the overwritten byte. -/
theorem overwrite_frame {m : Model} {fp : Footprint} {t s : Sparse.State}
    {loc : Location} {v w : Sparse.Scalar} (values : m.scalarRel v w)
    (frame : Frame m fp t s) :
    Frame m fp (overwrite t loc v) (overwrite s loc w) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.overwrite_frame values frame

/-- Exact framing is one way to transport a cyclic frame. -/
theorem frame_of_keeps {m : Model} {fp : Footprint} {t s t' s' : Sparse.State}
    (frame : Frame m fp t s) (keeps : ∀ p ∈ fp, Keeps p t t' ∧ Keeps p s s') :
    Frame m fp t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.frame_of_keeps frame keeps

/-- A paired peer effect updates a cyclic frame on any footprint. -/
theorem frame_effect {m : Model} {write fp : Footprint} {t s t' s' : Sparse.State}
    (frame : Frame m fp t s) (effect : PeerEffect m.scalarRel write t s t' s') :
    Frame m fp t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.frame_effect frame effect

/-- A split of an ordinary footprint preserves every cyclic/ordinary block separation. -/
theorem split_policy {m : Model} {loops : Layout} {fs : List Footprint} {j : Nat} {parent child : Footprint}
    (policy : Footprints m loops fs) (split : Split fs j parent child) :
    Footprints m loops (splitFootprints fs j parent child) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.split_policy policy split

/-- An actual ordinary birth keeps every old cyclic slot and still leaves its ordinary footprint empty. -/
theorem slots_birth {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' s' : Pool} {j : Nat} {plan : Spin.Tree.Plan} {parent child : Footprint}
    {ct cs : Source.Expr}
    (before : Slots m loops fs plans t s) (atPlan : plans[j]? = some (some plan))
    (matched : Fork.Matched m.sourceProgram (j + 1) ct cs t s t' s') :
    Slots m loops (splitFootprints fs j parent child) (Spin.Tree.consume plans j plan) t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.slots_birth before atPlan matched

/-- A relational cyclic slot is live on both original pools and selectable on target. -/
theorem cyclic_progress {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s : Pool} {j : Nat} {loop : Site}
    (tables : Tables m loops) (found : loops.at j = some loop) (slots : Slots m loops fs plans t s) :
    Fork.activeAt t (j + 1) ∧ Fork.activeAt s (j + 1) ∧ ∃ next, Fork.Step m.targetProgram t (j + 1) [] next :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.cyclic_progress tables found slots

/-- Match a physical cyclic dispatch, store, or bind. The renewed cyclic frames and exact unselected ordinary frames use the true shared heaps. -/
theorem match_selected {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {t s t' : Pool} {j : Nat} {loop : Site} {spawned : List Source.Expr}
    (tables : Tables m loops) (found : loops.at j = some loop)
    (policy : Footprints m loops fs) (before : Slots m loops fs plans t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
        Slots m loops fs plans t' s' ∧ KeepsOthers fs (j + 1) t s t' s' ∧
        PeerEffect m.scalarRel loop.footprint t.state s.state t'.state s'.state :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.match_selected tables found policy before actual

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry (RootWithAliases OwnersBelow)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled (initial model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree (CallerFrames EntryPosition)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop (Layout Site park)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS (ScopeSite ScopePrograms Away EntryBodies PhaseUsing)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler (Model)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer (Separate)

/-- Derive the literal aliased entry with relational cyclic sites. Ordinary
and fork footprints retain the existing callee-disjoint policy. -/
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
        (∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, Away plan p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.literal_related_using pending related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers sites readApart
    stores otherBlocks peers incomingCycles targetBound sourceBound publicCycles apart loopDisjoint publicPeers pairwise


/-- Move a paired peer overwrite through the remaining literal entry and its continuation. -/
theorem entry_overwrite {m : Model} {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    (caller : CallerOverwrite m phase admit) : CallerOverwrite m (Spin.Tree.EntryPosition m phase) admit :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.entry_overwrite caller

/-- The checked CPS caller supports a public cyclic overwrite even at a callee store site. -/
theorem cps_overwrite {m : Model} {plan : List ScopeSite} {reads : Sparse.Place → Prop}
    {pending : Source.Expr → Source.Expr → Prop} :
    CallerOverwrite m (Spin.Tree.EntryPosition m (PhaseUsing m plan reads pending)) (Away plan) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.cps_overwrite

/-- Close the complete growing relation across an actual cyclic selection, including literal entry and every pending fork certificate. -/
theorem match_cyclic {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop}
    {t s t' : Pool} {j : Nat} {loop : Site} {spawned : List Source.Expr}
    (tables : Tables m loops) (found : loops.at j = some loop)
    (policy : Footprints m loops fs) (caller : CallerOverwrite m phase admit)
    (admitted : ∀ p ∈ loop.footprint, admit p)
    (before : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    spawned = [] ∧ t'.threads.length = t.threads.length ∧
      ∃ s', Fork.Step m.sourceProgram s (j + 1) [] s' ∧
        Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t' s' ∧
        KeepsOthers fs (j + 1) t s t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.match_cyclic tables found policy caller admitted before actual

/-- Invert a noncyclic peer selection, including a fork, on the original
pools. The checked effect preserves every cyclic byte and borrow tree. -/
theorem match_noncyclic {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {framedRel : List Footprint → Pool → Pool → Prop}
    {t s t' : Pool} {j : Nat} {spawned : List Source.Expr}
    (transport : Spin.Entry.FrameTransport m framedRel) (policy : Footprints m loops fs)
    (before : Related m loops framedRel fs plans t s) (visible : loops.at j = none)
    (actual : Fork.Step m.targetProgram t (j + 1) spawned t') :
    ∃ sourceSpawned fs' plans' s', Fork.Step m.sourceProgram s (j + 1) sourceSpawned s' ∧
      Footprints m loops fs' ∧ Related m loops framedRel fs' plans' t' s' ∧
      Spin.Tree.PeerChange m j fs plans t.state s.state fs' plans' t'.state s'.state ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.match_noncyclic transport policy before visible actual

/-- Lift exact ordinary keeps and the checked caller effect to the full
growing relation. Only cyclic footprints gain related new bytes. -/
theorem after_caller {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s t' s' : Pool} {n : Nat}
    (policy : Footprints m loops fs)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, admit p)
    (before : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (actual : Fork.Step m.targetProgram t 0 [] t')
    (source : Fork.Finite.Steps m.sourceProgram s (List.replicate n 0) s')
    (length : s'.threads.length = s.threads.length)
    (position : Spin.Tree.Caller.At phase t' s')
    (effect : CallerEffect m admit t.state s.state t'.state s'.state) :
    Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t' s' ∧
      t'.threads.length = t.threads.length :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.after_caller policy admitted before actual source length position effect

/-- Match every physical selected index using the separate caller, cyclic and ordinary clauses. -/
theorem ranked_step {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s t' : Pool} {i : Nat} {spawned : List Source.Expr}
    (caller : Spin.Tree.Caller m phase admit) (move : CallerMoves m phase admit)
    (overwrite : CallerOverwrite m phase admit)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, admit p)
    (tables : Tables m loops) (policy : Footprints m loops fs)
    (before : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) (actual : Fork.Step m.targetProgram t i spawned t') :
    ∃ n fs' plans' s', Fork.Finite.Steps m.sourceProgram s (List.replicate n i) s' ∧
      Footprints m loops fs' ∧ Related m loops (Spin.Tree.CallerFrames m phase admit) fs' plans' t' s' ∧
      t'.threads.length + Spin.Tree.remaining plans' = t.threads.length + Spin.Tree.remaining plans ∧
      (n = 0 → spawned = [] ∧ physicalRank t' i < physicalRank t i) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.ranked_step caller move overwrite admitted tables policy before safe actual

/-- Apply the existing ranked finite and fair-round scheduler to the closed relational pools. -/
theorem adequacy_for {m : Model} {loops : Layout} {fs : List Footprint} {plans : Spin.Tree.Plans}
    {phase : Slot → Slot → Prop} {admit : Sparse.Place → Prop} {t s : Pool}
    (caller : Spin.Tree.Caller m phase admit) (move : CallerMoves m phase admit)
    (overwrite : CallerOverwrite m phase admit)
    (admitted : ∀ {j loop}, loops.at j = some loop → ∀ p ∈ loop.footprint, admit p)
    (tables : Tables m loops) (policy : Footprints m loops fs)
    (related : Related m loops (Spin.Tree.CallerFrames m phase admit) fs plans t s)
    (safe : Fork.Finite.Safe m.sourceProgram s) :
    Adequacy m loops (Spin.Tree.CallerFrames m phase admit) plans t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational.adequacy_for caller move overwrite admitted tables policy related safe

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Fork.Family.Spin.Tree.MultiLoop.Relational
