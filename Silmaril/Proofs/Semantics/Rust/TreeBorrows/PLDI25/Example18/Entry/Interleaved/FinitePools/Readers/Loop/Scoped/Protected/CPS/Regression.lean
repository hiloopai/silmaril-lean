module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Init
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Run
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Frame
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Pool
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Entry
open Example18.Entry.Interleaved.FinitePools
open Example18.Entry.Interleaved.FinitePools.Readers (ReadSites)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop (Peers Tables fn call)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped (GCertificate)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected (IncomingSite)
open Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
open Scheduled (model initial)
open PhaseScheduler (Model Slot)
open PhaseScheduler.Peer (StablePermit)
open OpenCall (overwrite seq)
open Concurrent (PoolSafe PoolSteps)
open Callee.Read.Scoped.Protected.Nested (Scope)
open Callee.Read.Scoped.Protected.Stack (unwindState)
open Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Adequacy (append_steps)

private theorem singleton_footprint {p q : Sparse.Place} {i : Nat} {fp : Footprint}
    (found : ([[p]] : List Footprint)[i]? = some fp) (member : q ∈ fp) : i = 0 ∧ q = p := by
  cases i with
  | zero =>
    cases Option.some.inj found
    exact ⟨rfl, List.mem_singleton.mp member⟩
  | succ i => cases i <;> cases found

private theorem prefix_pool {program : OpenCall.Program} {ref cell : Block} {n : Nat}
    {t u : Slot} (run : Interleaved.Prefix program ref cell n t u) (peer : Thread) :
    PoolSteps (Scheduled.Step program) (pool t [peer]) (List.replicate n 0) (pool u [peer]) := by
  induction run with
  | done => exact .refl
  | advance actual _ ih => exact .cons (.run rfl (Interleaved.Pool.edge actual)) ih

private theorem unwind_written_heap (state : Sparse.State) (scopes : List Scope) :
    (unwindState state scopes).heap = state.heap := by
  induction scopes generalizing state with
  | nil => rfl
  | cons top outer ih => exact ih (Callee.Read.Scoped.closed state top.call)

theorem three_scope_entry {programT programS : OpenCall.Program}
    {rel : OpenCall.ScalarRel} {view : HeapletView} {owners : CallMap} {t s : Sparse.State}
    {loc : Location} {old : Sparse.NumericTag} {reads allowed : Sparse.Place → Prop} {plan : List ScopeSite}
    {p : Sparse.Place} {v w : Sparse.Scalar} {argFT argFS argGT argGS : Source.Result}
    (related : StateRel rel view owners t s) (wfT : Source.StateWF t) (wfS : Source.StateWF s)
    (rootT : RootWithAliases t loc old) (rootS : RootWithAliases s loc old)
    (publicByte : PublicAt rel t.heap s.heap loc) (bounds : OwnersBelow owners s.nextTag)
    (incoming : ∀ node ∈ plan, IncomingSite node.borrow view owners loc allowed t s)
    (distinct : plan.Pairwise (fun a b => b.block ≠ a.block)) (depth : plan.length = 3)
    (bodyF : EntryBodies programT programS argFT argFS plan)
    (helpers : ∀ node ∈ plan, Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.Nested.HelperBodies
      programT programS node.helper node.borrow)
    (bodyG : GCertificate programT programS argGT argGS reads allowed rel)
    (sites : ReadSites reads view owners loc t s) (readApart : ∀ q, reads q → Away plan q)
    (stores : ∀ q, allowed q → Callee.PublicStore view owners loc t s q)
    (otherBlocks : ∀ q, allowed q → q.location.1 ≠ loc.1) (zero : rel (.integer 0) (.integer 0))
    (permitT : StablePermit p t) (permitS : StablePermit p s)
    (visible : p.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners p.location)
    (storesApart : ∀ q, allowed q → p.location.1 ≠ q.location.1) (apart : Away plan p)
    (spinT : programT "spin" = some (fn p v)) (spinS : programS "spin" = some (fn p w)) (values : rel v w)
    (safe : PoolSafe (Scheduled.Step programS) (pool (initial s loc old argFS argGS false) [.inl call])) :
    ∃ block,
      let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
      ThreeScopeTrace m plan reads p v w (pool (initial t loc old argFT argGT true) [.inl call])
        (pool (initial s loc old argFS argGS false) [.inl call]) := by
  let target := pool (initial t loc old argFT argGT true) [.inl call]
  let source := pool (initial s loc old argFS argGS false) [.inl call]
  have initialPeers : FramesFor (Peers rel p v w) [[p]] target source := by
    refine ⟨rfl, rfl, ?_⟩
    intro j fp found
    cases j with
    | zero =>
      cases Option.some.inj found
      exact ⟨_, _, rfl, rfl, .call (by simp), fun q mem => List.mem_singleton.mp mem ▸ permitT,
        fun q mem => List.mem_singleton.mp mem ▸ permitS⟩
    | succ j => cases j <;> cases found
  have publicPeers {j : Nat} {fp : Footprint} {q : Sparse.Place} (found : ([[p]] : List Footprint)[j]? = some fp)
      (member : q ∈ fp) : q.location.1 ≠ loc.1 ∧ ¬ view.privateAt owners q.location :=
    (singleton_footprint found member).2.symm ▸ visible
  have storePeers {j : Nat} {fp : Footprint} {q : Sparse.Place} (found : ([[p]] : List Footprint)[j]? = some fp)
      (member : q ∈ fp) (site : Sparse.Place) (allowed : allowed site) : q.location.1 ≠ site.location.1 :=
    (singleton_footprint found member).2.symm ▸ storesApart site allowed
  have pairwise {i j : Nat} {a b : Footprint}
      (left : ([[p]] : List Footprint)[i]? = some a) (right : ([[p]] : List Footprint)[j]? = some b)
      (ne : i ≠ j) {q r : Sparse.Place} (qIn : q ∈ a) (rIn : r ∈ b) : q.location.1 ≠ r.location.1 :=
    (ne ((singleton_footprint left qIn).1.trans (singleton_footprint right rIn).1.symm)).elim
  obtain ⟨block, policy, programs, atFT, atFS, preT, preS, held⟩ :=
    literal_ready related wfT wfS rootT rootS publicByte bounds incoming distinct bodyF helpers bodyG
      sites readApart stores otherBlocks zero initialPeers (fun {_ _} found {_} member => publicPeers found member)
      (fun {_ _} found {_} member => storePeers found member)
      (fun {_ _ _ _} left right ne {_ _} hq hr => pairwise left right ne hq hr)
  let m := model programT programS allowed rel Eq view owners s loc old block argFT argFS argGT argGS
  have tables : Tables m p v w := ⟨spinT, spinS, values⟩
  have sep := (policy.permit (j := 0) (footprint := [p]) rfl (p := p) (by simp)).toSeparate
  obtain ⟨_, atP⟩ := permitT.allocated
  have keep := (Interleaved.Access.transport (p := p) (v := .poison) sep.protectedBlock sep.pointerBlock atP preT).2
  have permit := PhaseScheduler.Peer.Reciprocal.preserve keep permitT
  obtain ⟨live, nowT, nowS, count, liveFrame, livePermit, openRun⟩ :=
    open_plan programs held permit apart (.inl call)
  have count3 : live.length = 3 := by simpa [depth] using count
  let focus : Thread := .inl (Source.fill (frames live m.restFT) (body []))
  have first := prefix_pool preT (.inl call)
  have opened : PoolSteps (Scheduled.Step m.targetProgram) (pool (PhaseScheduler.entryT m atFT) [.inl call])
      (0 :: List.replicate (plan.length * 5) 0) (pool (focus, nowT) [.inl call]) :=
    .cons (.run (i := 0) rfl (dispatch_f programs atFT)) openRun
  have before : PoolSteps (Scheduled.Step m.targetProgram) target (List.replicate 28 0) (pool (focus, nowT) [.inl call]) := by
    have join := append_steps first opened
    simpa [depth] using join
  have peer := Example18.Entry.Interleaved.FinitePools.Readers.Loop.cycle_at (main := focus) tables.target livePermit
  obtain ⟨oldT, atT⟩ := livePermit.allocated
  have domT : (nowT.heap p.location).isSome = true := by simp [atT]
  have domain := (Callee.Read.Scoped.Protected.Stack.world liveFrame.held).framed.related.heapDomain p.location
  obtain ⟨oldS, atS⟩ := Option.isSome_iff_exists.mp (domain.trans domT)
  have written := overwrite_frame liveFrame sep apart tables.values atT atS
  obtain ⟨restored, closes⟩ := close_plan written (.inl call)
  have unwind := append_steps peer closes
  have full := append_steps before unwind
  have both : Related m plan reads p v w [[p]] target source :=
    ⟨_, _, rfl, rfl, initialPeers, .inl ⟨11, .pair preT preS (.inl (.dispatch held))⟩⟩
  have permits : Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.PeerSites plan [[p]] :=
    fun found member => (singleton_footprint found member).2.symm ▸ apart
  obtain ⟨matched, reached, matchedRun, finalRel, sameSchedule⟩ :=
    match_steps programs tables policy permits both safe full
  refine ⟨block, live, nowT, nowS, matched, reached, count3, liveFrame.held, written.held, before,
    peer, ?_, ?_, restored.ready, matchedRun, ?_, finalRel⟩
  · simpa [count3] using closes
  · rw [unwind_written_heap]
    simp [overwrite]
  · simpa [count3] using sameSchedule

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS
