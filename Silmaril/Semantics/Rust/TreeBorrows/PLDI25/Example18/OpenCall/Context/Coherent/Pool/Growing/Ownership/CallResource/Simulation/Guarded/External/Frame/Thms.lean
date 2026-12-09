module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Transport
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Closing

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

open OpenCall (Program)
open Iris Iris.BI

/-- Relate frame filling to the existing runtime evaluation-context syntax. -/
theorem fill_code (frames : List Let) (thread : Example18.Thread) :
    (fillThread frames thread).elim id Result.toExpr =
      Source.fill (frames.map fun f => .letRhs f.binder f.tail) (thread.elim id Result.toExpr) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_code frames thread

/-- Compose two selected-slot let stacks in runtime order. -/
theorem fill_append (inner outer : List Let) (i : Nat) (p : Example18.Pool) :
    fillPool (inner ++ outer) i p = fillPool outer i (fillPool inner i p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_append inner outer i p

/-- Filling maps the existing selected lookup. -/
theorem lookup_here {frames : List Let} {p : Example18.Pool} {i : Nat} :
    (fillPool frames i p).threads[i]? = p.threads[i]?.map (fillThread frames) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.lookup_here

/-- Filling preserves foreign lookups. -/
theorem lookup_other {frames : List Let} {p : Example18.Pool} {i j : Nat} (apart : i ≠ j) :
    (fillPool frames i p).threads[j]? = p.threads[j]? :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.lookup_other apart

/-- Installing code with the runtime thread constructor makes the slot canonical. -/
theorem canonical_replace {p : Example18.Pool} {i : Nat} {e : Source.Expr} {s : Sparse.State} :
    Canonical (p.replace i (asThread e) s) i :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.canonical_replace

/-- Lift an actual physical selection through a stack of let frames. -/
theorem fill_step {program : Program} {frames : List Let} {p q : Example18.Pool} {i j : Nat}
    (step : Concurrent.PoolStep (Activation.Step program) p j q) :
    Concurrent.PoolStep (Activation.Step program) (fillPool frames i p) j (fillPool frames i q) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_step step

/-- Invert any framed selection while the designated RHS is still running. -/
theorem invert_selected {program : Program} {frames : List Let} {p next : Example18.Pool}
    {i : Nat} {e : Source.Expr} (atCode : p.threads[i]? = some (.inl e)) (running : e.toResult = none)
    (step : Concurrent.PoolStep (Activation.Step program) (fillPool frames i p) i next) :
    ∃ q, Concurrent.PoolStep (Activation.Step program) p i q ∧ next = fillPool frames i q :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.invert_selected atCode running step

/-- When the designated RHS has returned, the next selection binds the innermost let. -/
theorem selected_return_iff {program : Program} (f : Let) (rest : List Let)
    {p next : Example18.Pool} {i : Nat} {r : Source.Result} (found : p.threads[i]? = some (.inr r)) :
    Concurrent.PoolStep (Activation.Step program) (fillPool (f :: rest) i p) i next ↔
      next = fillPool rest i (p.replace i (asThread (f.tail.bindResult f.binder r)) p.state) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.selected_return_iff f rest found

/-- Lift a same-slot physical replay with its original thread count. -/
theorem fill_replay {program : Program} {frames : List Let} {p q : Example18.Pool} {i : Nat}
    (run : Replay (Activation.Step program) i p q) :
    Replay (Activation.Step program) i (fillPool frames i p) (fillPool frames i q) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_replay run

/-- Project reachable source safety from the filled pool. -/
theorem safe_unfilled {program : Program} {frames : List Let} {p : Example18.Pool} {i : Nat}
    (canonical : Canonical p i) (safe : Concurrent.PoolSafe (Activation.Step program) (fillPool frames i p)) :
    Concurrent.PoolSafe (Activation.Step program) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.safe_unfilled canonical safe

variable {GF : BundledGFunctors} {Phase : Type}
variable {target source : Program} {kt ks : List Let}
variable {world localResources innerPost outerPost post : Assertion GF Phase}

local bi (IProp GF)

/-- Transport an unfilled Iris simulation through paired stacks of runtime let frames. -/
theorem transport (resource : ResourceFrame kt ks world localResources)
    (observe : ∀ p, innerPost p ⊢ outerPost (fillPosition kt ks p)) :
    let inner := Sim (Activation.Step target) (Activation.Step source) world localResources innerPost;
    let outer := Sim (Activation.Step target) (Activation.Step source) world localResources outerPost;
    ⊢ (∀ p : Position Phase, ⌜Canonical p.source p.slot⌝ -∗ inner p -∗ outer (fillPosition kt ks p)) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.transport resource observe

variable {ext : ResultRel GF} {site : Site} {slot : Nat}
variable {admit : Position Phase → Source.Result → Source.Result → Prop}

/-- Framing the applied body at the selected slot gives the actual dispatch layout. -/
theorem fill_site (site : Site) (p : Position Phase) (et es : Source.Expr) :
    fillPosition [⟨site.binder, site.targetTail⟩] [⟨site.binder, site.sourceTail⟩]
      (replaceCode p et es) = site.bodyAt p et es :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_site site p et es

/-- Transport the related terminal results and their linear resources to the two let RHSs. -/
theorem fill_result (resource : ResourceFrame [⟨site.binder, site.targetTail⟩]
    [⟨site.binder, site.sourceTail⟩] world localResources) {p : Position Phase} :
    BodyReturns ext slot localResources p ⊢ BodyResult ext site slot localResources
      (fillPosition [⟨site.binder, site.targetTail⟩] [⟨site.binder, site.sourceTail⟩] p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_result resource

/-- Derive a caller-specific contract from an unfilled installed body. -/
theorem fill_installed
    (table : InstalledBody target source world localResources ext site.name slot admit)
    (resource : ResourceFrame [⟨site.binder, site.targetTail⟩]
      [⟨site.binder, site.sourceTail⟩] world localResources) :
    Installed target source world localResources ext site slot admit :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.fill_installed table resource

/-- Close an installed call from an unfilled Iris proof at the original slot and postcondition. -/
theorem close_unfilled {p : Position Phase}
    (table : InstalledBody target source world localResources ext site.name p.slot admit)
    (resource : ResourceFrame [⟨site.binder, site.targetTail⟩]
      [⟨site.binder, site.sourceTail⟩] world localResources)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p admit) -∗ sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.close_unfilled table resource frame

/-- Establish the body result from the two actual return slots. -/
theorem return_unfilled {p : Position Phase} {rt rs : Source.Result}
    (same : p.slot = slot)
    (foundT : p.target.threads[slot]? = some (.inr rt)) (foundS : p.source.threads[slot]? = some (.inr rs)) :
    ⊢ ext slot rt rs -∗ Sim (Activation.Step target) (Activation.Step source) world localResources
      (BodyReturns ext slot localResources) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.return_unfilled same foundT foundS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
