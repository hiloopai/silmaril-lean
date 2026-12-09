module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectorEnd.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Close

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18

/-- The physical close preserves the heap and counters and removes only the
selected live call ID after applying the snapshot's block patches. -/
theorem exit_effect {s next : Sparse.State} {c : CallId} {out : Thread}
    (actual : Step s (exit c) out next) :
    out = .inl afterExit ∧ next.heap = s.heap ∧ next.nextTag = s.nextTag ∧
      next.nextCall = s.nextCall ∧ next.calls = s.calls.filter (· != c) := by
  obtain ⟨rfl, _, _, _, _, _, rfl⟩ := step_exit_iff.mp actual
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A covering fold that preserves the explicit block map characterizes the
block component of every actual close, regardless of the enumerated plan. -/
theorem exit_preserves_blocks {s next : Sparse.State} {c : CallId} {out : Thread} {plan : ProtectorEnd.EndPlan}
    (cover : plan.Covers s.blocks c)
    (stable : ProtectorEnd.accessAll s.blocks s.calls c plan = some s.blocks)
    (actual : Step s (exit c) out next) :
    next.blocks = s.blocks := by
  obtain ⟨_, _, _, _, actualCover, run, rfl⟩ := step_exit_iff.mp actual
  exact ProtectorEnd.accessAll_eq_of_covers actualCover cover run stable

/-- In a block-preserving close, physical WF follows by weakening protector
liveness along the actual removal. This uses stability of the explicit block map. -/
theorem exit_preserves_stable_wf {s next : Sparse.State} {c : CallId} {out : Thread}
    (wf : Source.StateWF s) (actual : Step s (exit c) out next)
    (sameBlocks : next.blocks = s.blocks) : Source.StateWF next := by
  obtain ⟨_, _, blocks, _, _, _, rfl⟩ := step_exit_iff.mp actual
  change blocks = s.blocks at sameBlocks
  cases sameBlocks
  have active {p : Option Protector} (h : protectorActive (s.calls.filter (· != c)) p = true) :
      protectorActive s.calls p = true := by
    cases p with
    | none => cases h
    | some p =>
      have member : p.call ∈ s.calls.filter (· != c) := by simpa [protectorActive] using h
      simpa [protectorActive] using (List.mem_filter.mp member).1
  have uses {first : Sparse.Item} {off : Int}
      (h : Source.activeOrProtectedInit (s.calls.filter (· != c)) first off) :
      Source.activeOrProtectedInit s.calls first off := by
    rcases h with h | ⟨hlive | hperm, hinit⟩
    · exact .inl h
    · exact .inr ⟨.inl (active hlive), hinit⟩
    · exact .inr ⟨.inr hperm, hinit⟩
  refine {
    metadata := ?_
    items := wf.items
    roots := wf.roots
    moreInit := wf.moreInit
    moreActive := wf.moreActive
    protectedParents := ?_
    noActiveCousins := ?_ }
  · exact { wf.metadata with
      callsUnique := wf.metadata.callsUnique.filter _
      callsFresh := fun cid h => wf.metadata.callsFresh cid (List.mem_filter.mp h).1 }
  · intro b tree lookup parent mp child mc desc off ready live
    exact wf.protectedParents b tree lookup parent mp child mc desc off ready (active live)
  · intro b tree lookup first mf second ms cousin off guard
    exact wf.noActiveCousins b tree lookup first mf second ms cousin off (uses guard)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Close
