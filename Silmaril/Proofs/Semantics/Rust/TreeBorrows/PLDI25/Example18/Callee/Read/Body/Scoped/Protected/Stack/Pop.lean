module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Stack.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Protected.Nested.Close
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Scoped.Steps
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Body.Steps

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Example18.Callee.Read.Scoped (closed)
open Example18.Callee.Read.Scoped.Protected (Released ByteRead bytePlace)
open Example18.Callee.Read.Scoped.Protected.Nested (Scope)
open Example18.Callee.Read.Scoped.Protected.Stack
open PhaseScheduler (Model)
open Entry (OwnersBelow)
open Entry.Scheduled.Read (PublicRead)
open OpenCall (seq)

theorem pop {m : Model} {top : Scope} {outer : List Scope} {t s : Sparse.State} (held : Held m (top :: outer) t s)
    (framesT framesS : List Source.Frame) : Pops m top outer t s framesT framesS := by
  cases held with
  | cons live _ remaining =>
    exact ⟨Callee.Read.Scoped.Protected.close live framesT framesS, remaining⟩

theorem of_one {m : Model} {scope : Scope} {t s : Sparse.State}
    (held : scope.Live m t s) (below : OwnersBelow m.owners s.nextTag) : Held m [scope] t s := by
  obtain ⟨_, _, _, restored, wf, _, _⟩ := Callee.Read.Scoped.Protected.close held [] []
  exact .cons held (by simp [Away]) (.nil restored wf below)

theorem of_two {m : Model} {outer inner : Scope} {t s : Sparse.State}
    (held : Example18.Callee.Read.Scoped.Protected.Nested.Live m outer inner t s)
    (below : OwnersBelow m.owners s.nextTag) : Held m [inner, outer] t s := by
  have apart : Away inner.location.1 [outer] := by
    intro scope member
    cases List.mem_singleton.mp member
    exact held.disjoint
  exact .cons held.innerLive apart (of_one held.outerAfter below)

theorem to_two {m : Model} {outer inner : Scope} {t s : Sparse.State} (held : Held m [inner, outer] t s) :
    Example18.Callee.Read.Scoped.Protected.Nested.Live m outer inner t s := by
  cases held with
  | cons live apart rest =>
    cases rest with
    | cons outerLive _ _ => exact ⟨live, outerLive, apart outer (by simp)⟩

private theorem not_mem_unwind {s : Sparse.State} {call : CallId} (absent : call ∉ s.calls)
    (scopes : List Scope) : call ∉ (unwindState s scopes).calls := by
  induction scopes generalizing s with
  | nil => exact absent
  | cons top outer ih =>
    exact ih (s := closed s top.call) (fun found => absent (List.mem_filter.mp found).1)

theorem unwind {m : Model} {scopes : List Scope} {t s : Sparse.State} (held : Held m scopes t s)
    (restT restS : Source.Expr) : Unwinds m scopes t s restT restS := by
  induction held with
  | nil world wf _ => exact ⟨.refl, .refl, world, wf, rfl, by simp⟩
  | @cons top outer t s frame _ _ ih =>
    let tailT := unwindExpr restT outer
    let tailS := unwindExpr restS outer
    obtain ⟨closeT, _, closeS, _, _, erased, released⟩ := Callee.Read.Scoped.Protected.close frame
      [.letRhs none tailT] [.letRhs none tailS]
    have discardT := (Callee.Read.Scoped.checked [] (Callee.Read.Body.bind_head
      (program := m.targetProgram) (s := closed t top.call) (v := .poison) (binder := none) (body := tailT))).1
    have discardS := (Callee.Read.Scoped.checked [] (Callee.Read.Body.bind_head
      (program := m.sourceProgram) (s := closed s top.call) (v := .poison) (binder := none) (body := tailS))).1
    obtain ⟨runT, runS, world, wf, ownersEq, done⟩ := ih
    refine ⟨?_, ?_, world, wf, ?_, ?_⟩
    · change Concurrent.LocalSteps (Entry.Scheduled.Step m.targetProgram) ((outer.length + 1) * 2)
        (.inl (seq (.endCall (.val [.callId top.call])) tailT)) t (asThread restT) (unwindState (closed t top.call) outer)
      rw [Nat.succ_mul]
      exact .cons closeT (.cons discardT runT)
    · change Concurrent.LocalSteps (Entry.Scheduled.Step m.sourceProgram) ((outer.length + 1) * 2)
        (.inl (seq (.endCall (.val [.callId top.call])) tailS)) s (asThread restS) (unwindState (closed s top.call) outer)
      rw [Nat.succ_mul]
      exact .cons closeS (.cons discardS runS)
    · change unwindOwners ((top.model (model m outer)).owners.erase top.call) outer = m.owners
      rw [show (top.model (model m outer)).owners.erase top.call = (model m outer).owners from erased]
      exact ownersEq
    · intro scope member
      rcases List.mem_cons.mp member with rfl | outside
      · have absentT := not_mem_unwind released.targetEnded outer
        have absentS := not_mem_unwind released.sourceEnded outer
        exact ⟨absentT, absentS, by simp [unwindState, strongProtectorActive, absentT],
          by simp [unwindState, strongProtectorActive, absentS]⟩
      · exact done scope outside

theorem transport_read {m : Model} {scopes : List Scope} {t s : Sparse.State} {p : Sparse.Place}
    (held : Held m scopes t s) (away : Away p.location.1 scopes)
    (read : PublicRead m.view (model m scopes).owners m.loc t s p) :
    PublicRead m.view m.owners m.loc (unwindState t scopes) (unwindState s scopes) p := by
  induction held with
  | nil => exact read
  | cons top _ _ ih =>
    exact ih (fun scope mem => away scope (List.mem_cons_of_mem _ mem))
      (Callee.Read.Scoped.Protected.close_read top (away _ (by simp)) read)

private theorem close_byte {s : Sparse.State} {call : CallId} {p : Sparse.Place}
    (read : s.blocks.read s.calls p = some s.blocks)
    (other : ∀ tree, s.blocks p.location.1 = some tree →
      ∀ item ∈ tree, item.info.protector.map Protector.call ≠ some call) :
    (closed s call).blocks.read (closed s call).calls p = some (closed s call).blocks := by
  cases lookup : s.blocks p.location.1 with
  | none => simp [Sparse.Blocks.read, lookup, bind] at read
  | some tree => exact (Nested.read_filter_call lookup (other tree lookup)).trans read

theorem unwind_byte {m : Model} {scopes : List Scope} {t s : Sparse.State} {loc : Location}
    {tag : Sparse.NumericTag} (held : Held m scopes t s) (away : Away loc.1 scopes)
    (read : ByteRead m loc tag t s) : ByteRead m loc tag (unwindState t scopes) (unwindState s scopes) := by
  induction held with
  | nil => exact read
  | @cons top outer t s frame _ _ ih =>
    obtain ⟨v, w, values, atT, atS, readT, readS⟩ := read
    have apart := away top (by simp)
    exact ih (fun scope mem => away scope (List.mem_cons_of_mem _ mem))
      ⟨v, w, values, atT, atS, close_byte readT (frame.targetOther _ · apart), close_byte readS (frame.sourceOther _ · apart)⟩

theorem resumed_top {m : Model} {top : Scope} {outer : List Scope} {t s : Sparse.State}
    {tag : Sparse.NumericTag} (held : Held m (top :: outer) t s) (path : tag = top.old ∨ tag = top.via) :
    ByteRead m top.location tag (unwindState t (top :: outer)) (unwindState s (top :: outer)) := by
  cases held with
  | cons frame apart tail =>
    obtain ⟨v, w, related, heapT, heapS, readT, readS⟩ := Callee.Read.Scoped.Protected.resumed_read frame path
    change ByteRead m top.location tag (unwindState (closed t top.call) outer) (unwindState (closed s top.call) outer)
    exact unwind_byte tail apart ⟨v, w, related, heapT, heapS, readT, readS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Read.Scoped.Protected.Stack
