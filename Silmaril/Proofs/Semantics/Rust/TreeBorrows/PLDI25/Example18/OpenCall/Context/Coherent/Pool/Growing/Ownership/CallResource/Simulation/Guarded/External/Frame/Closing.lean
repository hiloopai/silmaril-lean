module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Physical
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame.Transport

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
open Iris Iris.BI ProofMode

variable {GF : BundledGFunctors} {Phase : Type}
variable {target source : Program} {world localResources post : Assertion GF Phase}
variable {ext : ResultRel GF} {site : Site} {slot : Nat}
variable {admit : Position Phase → Source.Result → Source.Result → Prop}

local bi (IProp GF)

theorem fill_site (site : Site) (p : Position Phase) (et es : Source.Expr) :
    fillPosition [⟨site.binder, site.targetTail⟩] [⟨site.binder, site.sourceTail⟩]
      (replaceCode p et es) = site.bodyAt p et es := by
  have code (e : Source.Expr) : (asThread e).elim id Result.toExpr = e := by cases e <;> rfl
  unfold fillPosition Site.bodyAt replaceCode
  dsimp only [Position.after]
  rw [fill_replace, fill_replace, ite_eq_left rfl, ite_eq_left rfl, replace_filled_here, replace_filled_here]
  simp only [fillThread, Let.wrap, code]
  rfl

theorem fill_result (resource : ResourceFrame [⟨site.binder, site.targetTail⟩]
    [⟨site.binder, site.sourceTail⟩] world localResources) {p : Position Phase} :
    BodyReturns ext slot localResources p ⊢ BodyResult ext site slot localResources
      (fillPosition [⟨site.binder, site.targetTail⟩] [⟨site.binder, site.sourceTail⟩] p) := by
  iunfold BodyReturns
  iintro ⟨%rt, %rs, %result, related, owned⟩
  obtain ⟨same, foundT, foundS⟩ := result
  ihave owned := (resource.localResources p).mpr $$ owned
  iunfold BodyResult
  iexists rt, rs
  iframe related owned
  ipureintro
  refine ⟨same, ?_⟩
  dsimp only [fillPosition, Position.after]
  unfold Site.atRhs
  rw [← same] at foundT foundS ⊢
  rw [lookup_here, lookup_here, foundT, foundS]
  exact ⟨rfl, rfl⟩

theorem fill_installed
    (table : InstalledBody target source world localResources ext site.name slot admit)
    (resource : ResourceFrame [⟨site.binder, site.targetTail⟩]
      [⟨site.binder, site.sourceTail⟩] world localResources) :
    Installed target source world localResources ext site slot admit := by
  intro fnS foundS
  obtain ⟨fnT, foundT, bodyProof⟩ := table fnS foundS
  refine ⟨fnT, foundT, ?_⟩
  intro p vt vs same atCall admitted
  have presentT : (p.target.threads[slot]?).isSome = true := by rw [← same, atCall.1]; rfl
  have presentS : (p.source.threads[slot]?).isSome = true := by rw [← same, atCall.2]; rfl
  let bare := replaceCode p (fnT.apply vt) (fnS.apply vs)
  have canonical : Canonical bare.source bare.slot := canonical_replace
  rw [← fill_site]
  iintro arguments
  ihave bareProof := bodyProof p vt vs same presentT presentS admitted $$ arguments
  iapply (transport resource (fun _ => fill_result (ext := ext) (slot := slot) resource))
    $$ %bare %canonical bareProof

theorem close_unfilled {p : Position Phase}
    (table : InstalledBody target source world localResources ext site.name p.slot admit)
    (resource : ResourceFrame [⟨site.binder, site.targetTail⟩]
      [⟨site.binder, site.sourceTail⟩] world localResources)
    (frame : CodeFrame world localResources) :
    let sim := Sim (Activation.Step target) (Activation.Step source) world localResources post;
    ⊢ (Input (Activation.Step source) world localResources p -∗ |==>
      Request (Activation.Step source) world localResources ext site sim p admit) -∗ sim p :=
  close_installed (fill_installed table resource) frame

theorem return_unfilled {p : Position Phase} {rt rs : Source.Result}
    (same : p.slot = slot)
    (foundT : p.target.threads[slot]? = some (.inr rt)) (foundS : p.source.threads[slot]? = some (.inr rs)) :
    ⊢ ext slot rt rs -∗ Sim (Activation.Step target) (Activation.Step source) world localResources
      (BodyReturns ext slot localResources) p := by
  iintro related
  iapply intro_post
  iintro input
  iunfold Input at input
  icases input with ⟨_, world, owned⟩
  imodintro
  iframe world
  iunfold BodyReturns
  iexists rt, rs
  iframe related owned
  ipureintro
  exact ⟨same, foundT, foundS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External.Frame
