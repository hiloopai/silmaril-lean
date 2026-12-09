module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Callee.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected

open Iris Iris.BI
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame (Let fillPool)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy (WithReadPublicHeap)

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation

/-- Invert or lift a copy at the selected slot under arbitrary runtime let-RHS frames. -/
theorem selected_copy_iff {program : OpenCall.Program} {frames : List Let} {i : Nat}
    {pool next : Example18.Pool} {place : Sparse.Place}
    (found : pool.threads[i]? = some (.inl (.copy (.place place)))) :
    Concurrent.PoolStep (Activation.Step program) (fillPool frames i pool) i next ↔
      ∃ v after,
        Source.PrimStep (Callee.BodyHead program) (.copy (.place place)) pool.state (.val v) after [] ∧
        next = returned frames i pool v after :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.selected_copy_iff found

/-- A safe filled pool yields an actual literal copy at the selected source slot. -/
theorem head_of_safe {program : OpenCall.Program} {frames : List Let} {pool : Example18.Pool}
    {i : Nat} {place : Sparse.Place}
    (found : pool.threads[i]? = some (.inl (.copy (.place place))))
    (safe : Concurrent.PoolSafe (Activation.Step program) (fillPool frames i pool)) :
    ∃ v after, Source.PrimStep (Callee.BodyHead program) (.copy (.place place))
      pool.state (.val v) after [] :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.head_of_safe found safe

variable {GF : BundledGFunctors}
  [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]
  [Program.Resource GF] [CallResource.Public.Resource GF] [Taint.Resource GF]

local bi (IProp GF)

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
        (.pointer q.location q.tag) (.pointer p.location p.tag) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.reducible names targetAt sourceAt size targetWF safe frame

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
        Results names.borrow.tags names.publicCalls vt vs ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.match_selected names targetAt sourceAt size targetWF sourceWF safe actual frame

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
      sim ⟨pPhase, i, fillPool kt i t, fillPool ks i s⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.guarded_copy_with names targetAt sourceAt size pPhase frame world localResources post openCopy closeCopy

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
      sim ⟨phase, i, fillPool kt i t, fillPool ks i s⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected.guarded_copy names targetAt sourceAt size phase frame post

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Composite.Copy.Selected
