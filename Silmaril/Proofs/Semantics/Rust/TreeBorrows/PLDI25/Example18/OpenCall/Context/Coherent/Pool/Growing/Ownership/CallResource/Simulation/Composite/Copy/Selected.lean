module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Source.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy
open Iris Iris.BI
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (Let fillPool)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy (WithReadPublicHeap)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (fill_step invert_selected lookup_here Canonical safe_unfilled)

/-- Invert or lift a copy at the selected slot under arbitrary runtime let-RHS frames. -/
theorem selected_copy_iff {program : OpenCall.Program} {frames : List Let} {i : Nat}
    {pool next : Example18.Pool} {place : Sparse.Place}
    (found : pool.threads[i]? = some (.inl (.copy (.place place)))) :
    Concurrent.PoolStep (Activation.Step program) (fillPool frames i pool) i next ↔
      ∃ v after,
        Source.PrimStep (Callee.BodyHead program) (.copy (.place place)) pool.state (.val v) after [] ∧
        next = returned frames i pool v after := by
  constructor
  · intro actual
    obtain ⟨inner, step, rfl⟩ := invert_selected found rfl actual
    cases step with
    | run lookup leaf =>
      cases Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
      obtain ⟨out, head, rfl⟩ := Callee.prim_iff.mp leaf
      obtain ⟨v, _, rfl, _⟩ := (Source.prim_step_copy_iff (Callee.bounds program) _ _ _ _ _).mp head
      exact ⟨v, _, head, rfl⟩
  · rintro ⟨v, after, head, rfl⟩
    exact fill_step (.run found (Callee.prim_iff.mpr ⟨.val v, head, rfl⟩))

/-- A safe filled pool yields an actual literal copy at the selected source slot. -/
theorem head_of_safe {program : OpenCall.Program} {frames : List Let} {pool : Example18.Pool}
    {i : Nat} {place : Sparse.Place}
    (found : pool.threads[i]? = some (.inl (.copy (.place place))))
    (safe : Concurrent.PoolSafe (Activation.Step program) (fillPool frames i pool)) :
    ∃ v after, Source.PrimStep (Callee.BodyHead program) (.copy (.place place))
      pool.state (.val v) after [] := by
  have canonical : Canonical pool i := by
    intro e lookup
    cases Sum.inl.inj (Option.some.inj (lookup.symm.trans found))
    rfl
  obtain ⟨_, _, step⟩ := safe_unfilled canonical safe .refl found
  obtain ⟨out, head, _⟩ := Callee.prim_iff.mp step
  obtain ⟨v, _, rfl, _⟩ :=
    (Source.prim_step_copy_iff (Callee.bounds program) place pool.state _ out []).mp head
  exact ⟨v, _, head⟩


section IrisRules

variable {GF : BundledGFunctors}
  [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

open Iris.ProofMode

/-- Use the filled source pool's safety to derive target progress while
retaining the original world, pointer, and linear frame. -/
theorem reducible (names : Composite.Names)
    {target source : Program.Table} {scalar : OpenCall.ScalarRel} {maps : Composite.Maps}
    {t s : Example18.Pool} {kt ks : List Let} {i : Nat} {p q : Sparse.Place}
    (targetAt : t.threads[i]? = some (.inl (.copy (.place q))))
    (sourceAt : s.threads[i]? = some (.inl (.copy (.place p))))
    (size : q.size = p.size) (targetWF : Source.StateWF t.state)
    (safe : Concurrent.PoolSafe (Activation.Step (Program.denote source)) (fillPool ks i s))
    (frame : IProp GF) :
    ⊢ WithReadPublicHeap names target source scalar maps t.state s.state ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ⌜∃ next, Concurrent.PoolStep (Activation.Step (Program.denote target))
        (fillPool kt i t) i next⌝ ∗
      WithReadPublicHeap names target source scalar maps t.state s.state ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame := by
  obtain ⟨_, _, sourceHead⟩ := head_of_safe sourceAt safe
  iintro input
  ihave ⟨%v, %after, %targetHead, world, pointer, frame⟩ :=
    public_copy_reducible names (Callee.bounds (Program.denote target))
      (Callee.bounds (Program.denote source)) size targetWF ⟨_, _, _, sourceHead⟩ frame $$ input
  have progress := (selected_copy_iff (frames := kt) targetAt).mpr ⟨v, after, targetHead, rfl⟩
  iframe world pointer frame
  exact pure_intro ⟨_, progress⟩

/-- Match every actual selected target copy, using safety of the filled source pool.
Both physical endpoints keep their original evaluation frames. -/
theorem match_selected (names : Composite.Names)
    {target source : Program.Table} {scalar : OpenCall.ScalarRel} {maps : Composite.Maps}
    {t s next : Example18.Pool} {kt ks : List Let} {i : Nat} {p q : Sparse.Place}
    (targetAt : t.threads[i]? = some (.inl (.copy (.place q))))
    (sourceAt : s.threads[i]? = some (.inl (.copy (.place p))))
    (size : q.size = p.size)
    (targetWF : Source.StateWF t.state) (sourceWF : Source.StateWF s.state)
    (safe : Concurrent.PoolSafe (Activation.Step (Program.denote source)) (fillPool ks i s))
    (actual : Concurrent.PoolStep (Activation.Step (Program.denote target)) (fillPool kt i t) i next)
    (frame : IProp GF) :
    ⊢ WithReadPublicHeap names target source scalar maps t.state s.state ∗
      PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame -∗
      ∃ vt : Sparse.Value, ∃ vs : Sparse.Value, ∃ back : Example18.Pool,
        ⌜next = returned kt i t vt next.state ∧
          back = returned ks i s vs back.state ∧
          Concurrent.PoolStep (Activation.Step (Program.denote source)) (fillPool ks i s) i back ∧
          Source.StateWF next.state ∧ Source.StateWF back.state⌝ ∗
        WithReadPublicHeap names target source scalar maps next.state back.state ∗
        Results names.borrow.tags names.publicCalls vt vs ∗ frame := by
  obtain ⟨v, before, sourceHead⟩ := head_of_safe sourceAt safe
  obtain ⟨vt, after, targetHead, rfl⟩ := (selected_copy_iff targetAt).mp actual
  iintro input
  ihave ⟨%targetVals, %sourceVals, %back, %matched, world, results, frame⟩ :=
    match_public_read_preserved_wf names (Callee.bounds _) (Callee.bounds _) size targetWF sourceWF
      ⟨_, _, _, sourceHead⟩ targetHead frame $$ input
  obtain ⟨targetEq, _, sourceStep, wt, ws⟩ := matched
  cases Expr.val.inj targetEq
  have matchedSource := (selected_copy_iff (program := Program.denote source) (frames := ks) sourceAt).mpr
    ⟨sourceVals, back, sourceStep, rfl⟩
  iexists vt, sourceVals, returned ks i s sourceVals back
  isplitr [world results frame]
  · exact pure_intro ⟨rfl, rfl, matchedSource, wt, ws⟩
  · isimp only [returned, fillPool, Concurrent.Pool.replace]
    iframe world results frame

private theorem returned_present {frames : List Let} {i : Nat} {pool : Example18.Pool}
    {v : Sparse.Value} {state : Sparse.State} (present : (pool.threads[i]?).isSome = true) :
    ((returned frames i pool v state).threads[i]?).isSome = true := by
  obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp present
  have bound := (List.getElem?_eq_some_iff.mp found).1
  change ((fillPool frames i (pool.replace i (.inr (.val v)) state)).threads[i]?).isSome = true
  rw [lookup_here]
  simp [Concurrent.Pool.replace, List.getElem?_set_self bound]

/-- Install the copy rule in a simulation whose world and local resources
are indexed by an enclosing phase. Opening and closing the copy's resources
use the real selected pools, and preserve the phase. -/
theorem guarded_copy_with {Phase : Type} (names : Composite.Names)
    {target source : Program.Table} {scalar : OpenCall.ScalarRel} {maps : Composite.Maps}
    {t s : Example18.Pool} {kt ks : List Let} {i : Nat} {p q : Sparse.Place}
    (targetAt : t.threads[i]? = some (.inl (.copy (.place q))))
    (sourceAt : s.threads[i]? = some (.inl (.copy (.place p))))
    (size : q.size = p.size) (pPhase : Phase) (frame : IProp GF)
    (world localResources post : Assertion GF Phase)
    (openCopy : (world ⟨pPhase, i, fillPool kt i t, fillPool ks i s⟩ ∗
        localResources ⟨pPhase, i, fillPool kt i t, fillPool ks i s⟩) ⊢
      ⌜Source.StateWF t.state ∧ Source.StateWF s.state⌝ ∗
        WithReadPublicHeap names target source scalar maps t.state s.state ∗ frame)
    (closeCopy : ∀ next back : Example18.Pool,
      (⌜Source.StateWF next.state ∧ Source.StateWF back.state⌝ ∗
        WithReadPublicHeap names target source scalar maps next.state back.state ∗ frame) ⊢
      world ⟨pPhase, i, next, back⟩ ∗ localResources ⟨pPhase, i, next, back⟩) :
    let sim := Sim (Activation.Step (Program.denote target)) (Activation.Step (Program.denote source))
      world localResources post;
    ⊢ PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) -∗
      (∀ vt : Sparse.Value, ∀ vs : Sparse.Value, ∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜next = returned kt i t vt next.state ∧ back = returned ks i s vs back.state ∧
          Concurrent.PoolStep (Activation.Step (Program.denote target)) (fillPool kt i t) i next ∧
          Concurrent.PoolStep (Activation.Step (Program.denote source)) (fillPool ks i s) i back⌝ -∗
        Results names.borrow.tags names.publicCalls vt vs -∗ ▷ sim ⟨pPhase, i, next, back⟩) -∗
      sim ⟨pPhase, i, fillPool kt i t, fillPool ks i s⟩ := by
  dsimp only
  iintro #pointer continuation
  iapply intro_step
  iintro input
  iunfold Input at input
  icases input with ⟨%poolInput, world, owned⟩
  ihave ⟨%wf, world, frame⟩ := openCopy $$ [$world $owned]
  ihave ⟨progress, world, _, frame⟩ :=
    reducible names (kt := kt) targetAt sourceAt size wf.1 poolInput.1 frame $$ [$world $pointer $frame]
  imodintro
  iunfold Advance
  iunfold Select
  isplitl [progress]
  · iexact progress
  · iintro %next %actual
    ihave ⟨%vt, %vs, %back, %matched, world, results, frame⟩ :=
      match_selected names targetAt sourceAt size wf.1 wf.2 poolInput.1 actual frame
        $$ [$world $pointer $frame]
    obtain ⟨targetEq, sourceEq, sourceStep, wt, ws⟩ := matched
    have targetPresent : (next.threads[i]?).isSome = true := by
      refine (congrArg (fun pool => (pool.threads[i]?).isSome) targetEq).trans ?_
      exact returned_present (by rw [targetAt]; rfl)
    have sourcePresent : (back.threads[i]?).isSome = true := by
      refine (congrArg (fun pool => (pool.threads[i]?).isSome) sourceEq).trans ?_
      exact returned_present (by rw [sourceAt]; rfl)
    have nextSafe : Concurrent.PoolSafe (Activation.Step (Program.denote source)) back :=
      replay_safe (replay_single sourceStep) poolInput.1
    ihave laterSim := continuation $$ %vt %vs %next %back %(And.intro targetEq
      (And.intro sourceEq (And.intro actual sourceStep))) results
    have restoredWF := And.intro wt ws
    ihave ⟨world, owned⟩ := closeCopy next back $$ [world frame]
    · iframe %restoredWF world frame
    imodintro
    iunfold Matched
    iexists pPhase, fillPool ks i s, back
    isplitr [world owned laterSim]
    · exact pure_intro ⟨replay_refl, sourceStep⟩
    · inext
      isplitr [laterSim]
      · iunfold Input
        dsimp only [Position.after]
        have ready : Concurrent.PoolSafe (Activation.Step (Program.denote source)) back ∧
            (next.threads[i]?).isSome = true ∧ (back.threads[i]?).isSome = true :=
          ⟨nextSafe, targetPresent, sourcePresent⟩
        iframe %ready world owned
      · dsimp only [Position.after]
        iexact laterSim

/-- Introduce guarded simulation for a public copy at the selected slot under
runtime let frames. The continuation receives related actual results after
one positive source selection, with the original slot, phase and postcondition. -/
theorem guarded_copy {Phase : Type} (names : Composite.Names)
    {target source : Program.Table} {scalar : OpenCall.ScalarRel} {maps : Composite.Maps}
    {t s : Example18.Pool} {kt ks : List Let} {i : Nat} {p q : Sparse.Place}
    (targetAt : t.threads[i]? = some (.inl (.copy (.place q))))
    (sourceAt : s.threads[i]? = some (.inl (.copy (.place p))))
    (size : q.size = p.size) (phase : Phase) (frame : IProp GF) (post : Assertion GF Phase) :
    let sim := Sim (Activation.Step (Program.denote target)) (Activation.Step (Program.denote source))
      (world names target source scalar maps) (fun _ => frame) post;
    ⊢ PublicScalar.Related names.borrow.tags names.publicCalls
        (.pointer q.location q.tag) (.pointer p.location p.tag) -∗
      (∀ vt : Sparse.Value, ∀ vs : Sparse.Value, ∀ next : Example18.Pool, ∀ back : Example18.Pool,
        ⌜next = returned kt i t vt next.state ∧ back = returned ks i s vs back.state⌝ -∗
        Results names.borrow.tags names.publicCalls vt vs -∗ ▷ sim ⟨phase, i, next, back⟩) -∗
      sim ⟨phase, i, fillPool kt i t, fillPool ks i s⟩ := by
  dsimp only
  iintro pointer continuation
  have openCopy :
      (Selected.world names target source scalar maps ⟨phase, i, fillPool kt i t, fillPool ks i s⟩ ∗ frame) ⊢
        ⌜Source.StateWF t.state ∧ Source.StateWF s.state⌝ ∗
          WithReadPublicHeap names target source scalar maps t.state s.state ∗ frame := by
    dsimp only [Selected.world, fillPool]
    iintro ⟨⟨wf, world⟩, frame⟩
    iframe wf world frame
  have closeCopy (next back : Example18.Pool) :
      (⌜Source.StateWF next.state ∧ Source.StateWF back.state⌝ ∗
          WithReadPublicHeap names target source scalar maps next.state back.state ∗ frame) ⊢
        Selected.world names target source scalar maps ⟨phase, i, next, back⟩ ∗ frame := by
    dsimp only [Selected.world]
    iintro ⟨wf, world, frame⟩
    iframe wf world frame
  iapply (guarded_copy_with (maps := maps) (scalar := scalar) names targetAt sourceAt size phase frame
    (Selected.world names target source scalar maps) (fun _ => frame) post openCopy closeCopy) $$
    pointer [continuation]
  iintro %vt %vs %next %back %edge results
  iapply continuation $$ %vt %vs %next %back %(And.intro edge.1 edge.2.1) results


end IrisRules

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected
