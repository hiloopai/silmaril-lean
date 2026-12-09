module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Lifting

import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Bind
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Protected

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open OpenCall (Program ScalarRel callExpr seq)
open TagView.Mixed (PrivateSeparated)
open CallResource.Simulation (Names)
open Iris Iris.BI

variable {GF : BundledGFunctors} {Phase : Type}
variable {target source : Program} {world localResources post : Assertion GF Phase}
variable {ext : ResultRel GF} {site : Site} {slot : Nat}

local bi (IProp GF)

/-- Match the physical let bindings at the selected result slots. -/
theorem bind_let {p : Position Phase} {rt rs : Source.Result}
    (found : site.atRhs p.slot p.target p.source rt.toExpr rs.toExpr)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ ▷ sim (site.bound p rt rs) -∗ sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.bind_let found frame

/-- Bind arbitrary related results by a paired physical let step before guarded resumption. -/
theorem resume_let (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (∀ p : Position Phase, ∀ rt : Source.Result, ∀ rs : Source.Result,
      ⌜p.slot = slot ∧ site.atRhs slot p.target p.source rt.toExpr rs.toExpr⌝ -∗
      ext slot rt rs -∗ ▷ sim (site.bound p rt rs)) -∗ Resume ext site slot sim :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.resume_let frame

/-- Open a call without assuming it is installed, restoring resources after actual source replay. -/
theorem expose_call {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    {vt vs : Source.Result} {sim : Assertion GF Phase}
    (atCall : site.atRhs p.slot p.target ready (callExpr site.name vt) (callExpr site.name vs))
    (replay : Replay (Activation.Step source) p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input (Activation.Step source) world localResources p ∗
      ext p.slot vt vs ∗ Resume ext site p.slot sim ==∗
      Request (Activation.Step source) world localResources ext site sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.expose_call atCall replay restore

/-- Resolve source lookup from physical safety, dispatch both installed immediate-result bodies,
and apply the open continuation at their actual pools. -/
theorem close_returning {p : Position Phase}
    (table : Returning target source ext site p.slot)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p) -∗ sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.close_returning table frame


variable {targetStep sourceStep : Step} {bodyPost : Assertion GF Phase}

/-- Absorb a terminal replay into the continuation at the same physical slot. -/
theorem resume_replayed {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    (replay : Replay sourceStep p.slot p.source ready) :
    let sim := Sim targetStep sourceStep world localResources post;
    let current := p.after phase p.target ready;
    ⊢ Input sourceStep world localResources current ∗ sim current ==∗
      Outcome targetStep sourceStep world localResources post sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.resume_replayed replay

/-- Bind a body postcondition to the next Iris simulation, returning the local resources.
The proof preserves target-only least recursion and uses the outer guard only with source progress. -/
theorem bind_post :
    let outer := Sim targetStep sourceStep world localResources post;
    let inner := Sim targetStep sourceStep world localResources bodyPost;
    ⊢ (∀ p : Position Phase, inner p -∗
      (∀ q : Position Phase, bodyPost q -∗ localResources q ∗ outer q) -∗ outer p) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.bind_post

/-- Match an actual inner let binding while keeping the surrounding caller let in the pool. -/
theorem bind_body_let {p : Position Phase} {rt rs : Source.Result} {et es : Source.Expr}
    {binder : Option String}
    (found : site.atRhs p.slot p.target p.source (.letE binder rt.toExpr et) (.letE binder rs.toExpr es))
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ ▷ sim (site.bodyAt p (et.bindResult binder rt) (es.bindResult binder rs)) -∗ sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.bind_body_let found frame

/-- Return related results and slot resources from the actual framed body endpoints. -/
theorem return_body {p : Position Phase} {rt rs : Source.Result}
    (slotEq : p.slot = slot) (results : site.atRhs slot p.target p.source rt.toExpr rs.toExpr) :
    ⊢ ext slot rt rs -∗
      Sim (Activation.Step target) (Activation.Step source) world localResources
        (BodyResult ext site slot localResources) p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.return_body slotEq results

/-- Open a call with an admission fact at the actual replay endpoint. -/
theorem expose_call_where {p : Position Phase} {phase : Phase} {ready : Example18.Pool}
    {vt vs : Source.Result} {sim : Assertion GF Phase}
    {admit : Position Phase → Source.Result → Source.Result → Prop}
    (atCall : site.callAt (p.after phase p.target ready) vt vs)
    (admitted : admit (p.after phase p.target ready) vt vs)
    (replay : Replay (Activation.Step source) p.slot p.source ready)
    (restore : (world p ∗ localResources p) ⊢ |==>
      (world (p.after phase p.target ready) ∗ localResources (p.after phase p.target ready))) :
    ⊢ Input (Activation.Step source) world localResources p ∗
      ext p.slot vt vs ∗ Resume ext site p.slot sim ==∗
      Request (Activation.Step source) world localResources ext site sim p admit :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.expose_call_where atCall admitted replay restore

/-- Close a source-indexed installed Iris body contract at actual paired dispatch.
The body returns resources and related results to the original continuation. -/
theorem close_installed {p : Position Phase}
    {admit : Position Phase → Source.Result → Source.Result → Prop}
    (table : Installed target source world localResources ext site p.slot admit)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p admit) -∗ sim p :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.close_installed table frame


variable [CallResource.Resource GF] [TagView.Resource GF] [HeapView.Resource GF]

/-- Use the protected activation rule under the caller let and resume at the post-write pools. -/
theorem protected_body_write {names : Names} {scalar : ScalarRel} {calls : CallResource.Table}
    {call : CallId} {payload : CallResource.Payload} {kinds : TagView.Table} {mt ms : HeapView.Map}
    {loc : Location} {tag : Sparse.NumericTag} {oldT oldS : Sparse.Scalar}
    {target source : Program} {valueT valueS : Int} {site : Site}
    {tailT tailS : Source.Expr} {t s : Example18.Pool} {i : Nat}
    (found : site.atRhs i t s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer valueT])) tailT)
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer valueS])) tailS))
    (ensures : CallResource.Ensures payload tag loc)
    (separateT : PrivateSeparated kinds mt tag loc.1) (separateS : PrivateSeparated kinds ms tag loc.1)
    (post : Assertion GF WritePhase) :
    let reservedPhase : WritePhase := ⟨kinds, mt, ms, .reserved, oldT, oldS⟩;
    let activePhase := reservedPhase.activate tag loc valueT valueS;
    let sim := Sim (Activation.Step target) (Activation.Step source)
      (writeWorld names scalar calls) (writerResources names call payload loc tag) post;
    ⊢ (∀ next : Example18.Pool, ∀ back : Example18.Pool,
      ⌜site.atRhs i next back (seq (.val [.poison]) tailT) (seq (.val [.poison]) tailS)⌝ -∗
        ▷ sim ⟨activePhase, i, next, back⟩) -∗ sim ⟨reservedPhase, i, t, s⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.protected_body_write found ensures separateT separateS post


end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
