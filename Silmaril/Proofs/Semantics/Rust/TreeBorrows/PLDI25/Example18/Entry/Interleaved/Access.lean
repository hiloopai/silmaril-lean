module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Scheduled.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Overwrite.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Trace
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.PhaseScheduler.Peer.Reciprocal.Access

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved
open PhaseScheduler (Slot)
open PhaseScheduler.Peer (Keeps Permit StablePermit)
open PhaseScheduler.Peer.Trace (read_away borrow_away overwrite_comm)
open PhaseScheduler.Peer.Reciprocal (keeps_store keeps_trans preserve)
open OpenCall (Program overwrite overwrite_domain)

theorem fresh_overwrite {s : Sparse.State} {p : Sparse.Place} {old value : Sparse.Scalar}
    {block : Block} (allocated : s.heap p.location = some old) (fresh : Allocation.FreshBlock s.heap block) :
    Allocation.FreshBlock (overwrite s p.location value).heap block := by
  have domain := overwrite_domain allocated value
  refine ⟨fun l occupied => fresh.above l ((domain l).symm.trans occupied), ?_⟩
  rcases fresh.attained with one | ⟨l, atHeap, last⟩
  · exact .inl one
  · exact .inr ⟨l, (domain l).trans atHeap, last⟩

private theorem allocation_overwrite {s : Sparse.State} {p : Sparse.Place} {block : Block}
    {value initialValue : Sparse.Scalar} (separate : p.location.1 ≠ block) :
    Allocation.withCell (overwrite s p.location value) block initialValue =
      overwrite (Allocation.withCell s block initialValue) p.location value := by
  have ne : p.location ≠ (block, 0) := fun h => separate (congrArg Prod.fst h)
  have heaps : (Allocation.withCell (overwrite s p.location value) block initialValue).heap =
      (overwrite (Allocation.withCell s block initialValue) p.location value).heap := by
    funext l
    by_cases atPeer : l = p.location
    · simp [Allocation.withCell, overwrite, atPeer, ne]
    · simp [Allocation.withCell, overwrite, atPeer]
  cases s
  simp only [Allocation.withCell, overwrite] at heaps ⊢
  rw [heaps]

private theorem retag_inv {s next : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {call : CallId} (run : Entry.retag s loc old call = some next) :
    ∃ tree parent blocks, s.calls.contains call = true ∧ s.blocks loc.1 = some tree ∧
      tree.find? (fun item => item.info.tag == old) = some parent ∧
      tree.any (fun item => item.info.tag == s.nextTag) = false ∧
      (replaceBlock s.blocks loc.1
        (Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree)).read
          s.calls ⟨loc, s.nextTag, 1⟩ = some blocks ∧
      next = {s with blocks, nextTag := s.nextTag + 1} := by
  cases live : s.calls.contains call with
  | false =>
    have absent : call ∉ s.calls := by simpa using live
    simp [Entry.retag, absent] at run
  | true =>
    have active : call ∈ s.calls := by simpa using live
    cases found : s.blocks loc.1 with
    | none => simp [Entry.retag, active, found] at run
    | some tree =>
      cases lookup : tree.find? (fun item => item.info.tag == old) with
      | none => simp [Entry.retag, active, found, lookup] at run
      | some parent =>
        cases tag : tree.any (fun item => item.info.tag == s.nextTag) with
        | true =>
          have present : ∃ item ∈ tree, item.info.tag = s.nextTag := by simpa using tag
          simp [Entry.retag, active, found, lookup, present] at run
        | false =>
          cases access : (replaceBlock s.blocks loc.1
              (Entry.insertChild parent (Entry.newChild parent.info.path s.nextTag call) tree)).read
                s.calls ⟨loc, s.nextTag, 1⟩ with
          | none => simp [Entry.retag, active, found, lookup, access] at run
          | some blocks =>
            simp [Entry.retag, active, found, lookup, access] at run
            exact ⟨tree, parent, blocks, rfl, rfl, lookup, tag, access, run.2.symm⟩

private theorem retag_keeps {s next : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {call : CallId} {p : Sparse.Place} (separate : p.location.1 ≠ loc.1)
    (run : Entry.retag s loc old call = some next) : Keeps p s next := by
  obtain ⟨_, _, _, _, _, _, _, access, rfl⟩ := retag_inv run
  exact ⟨rfl, (borrow_away separate access).trans (by simp [replaceBlock, separate])⟩

private theorem retag_overwrite {s next : Sparse.State} {loc : Location} {old : Sparse.NumericTag}
    {call : CallId} {p : Sparse.Place} {value : Sparse.Scalar}
    (run : Entry.retag s loc old call = some next) :
    Entry.retag (overwrite s p.location value) loc old call = some (overwrite next p.location value) := by
  obtain ⟨tree, _, _, live, found, lookup, tag, access, rfl⟩ := retag_inv run
  have active : call ∈ s.calls := by simpa using live
  have absent : ∀ item ∈ tree, item.info.tag ≠ s.nextTag := by simpa using tag
  simpa [Entry.retag, overwrite, active, found, lookup, access] using absent

theorem head {program : Program} {referent localBlock : Block} {p : Sparse.Place}
    {s next : Sparse.State} {e out : Source.Expr} {old value : Sparse.Scalar}
    (otherRef : p.location.1 ≠ referent) (otherCell : p.location.1 ≠ localBlock)
    (allocated : s.heap p.location = some old)
    (step : Head program referent localBlock e s out next []) :
    Head program referent localBlock e (overwrite s p.location value) out
      (overwrite next p.location value) [] ∧ Keeps p s next := by
  obtain ⟨rule, support⟩ := step
  have apart {block : Block} (atLocal : block = localBlock) : p.location.1 ≠ block :=
    fun eq => otherCell (eq.trans atLocal)
  cases rule with
  | @alloc _ block fresh noBlock =>
    obtain ⟨_, eqPlace, onBlock⟩ := support
    cases eqPlace
    have eq : block = localBlock := onBlock
    subst block
    have nextStep := Allocation.Head.alloc (program := program)
      (fresh_overwrite (value := value) allocated fresh) noBlock
    refine ⟨⟨?_, ⟨_, rfl, rfl⟩⟩, ?_⟩
    · rw [← allocation_overwrite otherCell]
      exact nextStep
    · have ne : p.location ≠ (localBlock, 0) := fun h => otherCell (congrArg Prod.fst h)
      exact ⟨by simp [Allocation.withCell, ne], by simp [Allocation.withCell, replaceBlock, otherCell]⟩
  | entry rule =>
    cases rule with
    | initCallIS => exact ⟨⟨.entry (.initCallIS _), trivial⟩, ⟨rfl, rfl⟩⟩
    | retagIS run =>
      exact ⟨⟨.entry (.retagIS (retag_overwrite run)), support⟩, retag_keeps
        (fun eq => otherRef (eq.trans support)) run⟩
    | copyBind rule =>
      cases rule with
      | bind result => exact ⟨⟨.entry (.copyBind (.bind result)), trivial⟩, ⟨rfl, rfl⟩⟩
      | copyZero size read =>
        have sep := apart support
        exact ⟨⟨.entry (.copyBind (.copyZero size ((read_away sep _ _).trans read))),
          support⟩, ⟨rfl, rfl⟩⟩
      | copyPositive size read borrow =>
        have sep := apart support
        exact ⟨⟨.entry (.copyBind (.copyPositive size ((read_away sep _ _).trans read) borrow)),
          support⟩, ⟨rfl, borrow_away sep borrow⟩⟩
    | openCall rule =>
      cases rule with
      | pure rule =>
        cases rule with
        | callPS | casePS | refPS => contradiction
        | letPS result => exact ⟨⟨.entry (.openCall (.pure (.letPS result))), trivial⟩, ⟨rfl, rfl⟩⟩
      | @write _ q original written _ updated size present tree access =>
        have sep : p.location.1 ≠ q.location.1 := fun eq => otherCell (eq.trans support)
        have ne : q.location ≠ p.location := fun eq => sep (congrArg Prod.fst eq.symm)
        have before : (overwrite s p.location value).heap q.location = some original := by
          simpa [overwrite, ne] using present
        have comm := congrArg (fun after =>
          {after with blocks := replaceBlock s.blocks q.location.1 updated})
          (overwrite_comm (s := s) (v := written) (w := value) ne)
        refine ⟨⟨?_, support⟩, keeps_store sep⟩
        rw [show overwrite {overwrite s q.location written with
          blocks := replaceBlock s.blocks q.location.1 updated} p.location value = _ from comm]
        exact .entry (.openCall (.write size before tree access))

theorem prim {program : Program} {referent localBlock : Block} {p : Sparse.Place}
    {s next : Sparse.State} {e out : Source.Expr} {old value : Sparse.Scalar}
    (otherRef : p.location.1 ≠ referent) (otherCell : p.location.1 ≠ localBlock)
    (allocated : s.heap p.location = some old)
    (step : Source.PrimStep (Head program referent localBlock) e s out next []) :
    Source.PrimStep (Head program referent localBlock) e (overwrite s p.location value) out
      (overwrite next p.location value) [] ∧ Keeps p s next := by
  obtain ⟨frames, redex, reduct, input, output, rule⟩ := step
  obtain ⟨lifted, kept⟩ := head (value := value) otherRef otherCell allocated rule
  exact ⟨⟨frames, redex, reduct, input, output, lifted⟩, kept⟩

theorem transport {program : Program} {referent localBlock : Block} {p : Sparse.Place}
    {n : Nat} {first last : Slot} {v old : Sparse.Scalar}
    (otherRef : p.location.1 ≠ referent) (otherCell : p.location.1 ≠ localBlock)
    (allocated : first.2.heap p.location = some old)
    (run : Prefix program referent localBlock n first last) :
    Prefix program referent localBlock n (first.1, overwrite first.2 p.location v)
      (last.1, overwrite last.2 p.location v) ∧ Keeps p first.2 last.2 := by
  induction run with
  | done => exact ⟨.done, ⟨rfl, rfl⟩⟩
  | advance step _ ih =>
    obtain ⟨edge, kept⟩ := prim (value := v) otherRef otherCell allocated step
    obtain ⟨tail, later⟩ := ih (kept.heap.trans allocated)
    exact ⟨.advance edge tail, keeps_trans kept later⟩

theorem advance {program : Program} {referent localBlock : Block} {p : Sparse.Place}
    {n : Nat} {first last : Slot} {e : Source.Expr} {next : Thread} {state : Sparse.State}
    (otherRef : p.location.1 ≠ referent) (otherCell : p.location.1 ≠ localBlock)
    (permit : StablePermit p first.2) (run : Prefix program referent localBlock (n + 1) first last)
    (running : first.1 = .inl e) (step : Scheduled.Step program first.2 e next state) :
    Prefix program referent localBlock n (next, state) last ∧ Keeps p first.2 state ∧
      StablePermit p state := by
  cases run with
  | advance planned rest =>
    cases running
    obtain ⟨out, actual, rfl⟩ := step
    obtain ⟨k, redex, reduct, h, j, rule⟩ := planned
    have same := Scheduled.primitive_unique ⟨k, redex, reduct, h, j, rule.1⟩ actual
    cases same
    obtain ⟨_, byte⟩ := permit.allocated
    have kept := (prim (value := .integer 0) otherRef otherCell byte
      ⟨k, redex, reduct, h, j, rule⟩).2
    exact ⟨rest, kept, preserve kept permit⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.Access
