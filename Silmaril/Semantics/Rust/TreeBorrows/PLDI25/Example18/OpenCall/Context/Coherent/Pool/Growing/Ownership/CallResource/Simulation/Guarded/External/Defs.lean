module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.PublicScalar.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External

open OpenCall (Program Function callExpr)
open Iris Iris.BI

variable {GF : BundledGFunctors} {Phase : Type}

local bi (IProp GF)

/-- External ownership is indexed by the physical continuation slot. -/
abbrev ResultRel (GF : BundledGFunctors) := Nat → Source.Result → Source.Result → IProp GF

section Public

variable [TagView.Resource GF]

/-- The public scalar slice of the frozen relation. Public call IDs need a
separate persistent resource and are supported here only against source poison. -/
def publicScalar (tags : GName) : Sparse.Scalar → Sparse.Scalar → IProp GF :=
  PublicScalar.withCalls tags (fun _ _ => iprop(False))

def publicValues (tags : GName) : Sparse.Value → Sparse.Value → IProp GF
  | [], [] => iprop(True)
  | a :: xs, b :: ys => iprop(publicScalar tags a b ∗ publicValues tags xs ys)
  | _, _ => iprop(False)

/-- Values are related pointwise. Places carry the public pointer relation
and equal sizes. This Tree Borrows slice does not use the slot index. -/
def publicResult (tags : GName) : ResultRel GF
  | _, .val v, .val w => publicValues tags v w
  | _, .place p, .place q => iprop(⌜p.size = q.size⌝ ∗
      publicScalar tags (.pointer p.location p.tag) (.pointer q.location q.tag))
  | _, _, _ => iprop(False)

end Public

/-- Erase public-tag ownership and retain the scalar observation.
Source poison permits any corresponding target scalar. -/
def publicValueObservation : Sparse.Value → Sparse.Value → Prop
  | [], [] => True
  | a :: xs, b :: ys => (a = b ∨ b = .poison) ∧ publicValueObservation xs ys
  | _, _ => False

def publicObservation : OpenCall.ResultRel
  | .val v, .val w => publicValueObservation v w
  | .place p, .place q => p = q
  | _, _ => False

/-- A literal `CallPS` in the RHS of the two caller let frames. -/
structure Site where
  name : String
  binder : Option String
  targetTail : Source.Expr
  sourceTail : Source.Expr

def Site.atRhs (site : Site) (slot : Nat) (t s : Example18.Pool)
    (rhsT rhsS : Source.Expr) : Prop :=
  t.threads[slot]? = some (.inl (.letE site.binder rhsT site.targetTail)) ∧
  s.threads[slot]? = some (.inl (.letE site.binder rhsS site.sourceTail))

def replaceCode (p : Position Phase) (t s : Source.Expr) : Position Phase :=
  p.after p.phase (p.target.replace p.slot (asThread t) p.target.state)
    (p.source.replace p.slot (asThread s) p.source.state)

def Site.callAt (site : Site) (p : Position Phase) (vt vs : Source.Result) : Prop :=
  site.atRhs p.slot p.target p.source (callExpr site.name vt) (callExpr site.name vs)

def Site.bodyAt (site : Site) (p : Position Phase) (et es : Source.Expr) : Position Phase :=
  replaceCode p (.letE site.binder et site.targetTail) (.letE site.binder es site.sourceTail)

def Site.bound (site : Site) (p : Position Phase) (rt rs : Source.Result) : Position Phase :=
  replaceCode p (site.targetTail.bindResult site.binder rt) (site.sourceTail.bindResult site.binder rs)

/-- Only the selected code changes in a pure dispatch or result binding. -/
def CodeFrame (world localResources : Assertion GF Phase) : Prop :=
  ∀ p t s, (world p ∗ localResources p) ⊢
    world (replaceCode p t s) ∗ localResources (replaceCode p t s)

/-- Return to the same caller slot under the same simulation/postcondition.
The consumer supplies the actual pair of pools with results in the let RHSs. -/
def Resume (ext : ResultRel GF) (site : Site) (slot : Nat) (sim : Assertion GF Phase) : IProp GF :=
  iprop(∀ p : Position Phase, ∀ rt : Source.Result, ∀ rs : Source.Result,
    ⌜p.slot = slot ∧ site.atRhs slot p.target p.source rt.toExpr rs.toExpr⌝ -∗
      ext slot rt rs -∗ sim p)

/-- Open-call handoff at iteration entry, before callee lookup. After source
replay it exposes the actual arguments, the restored input and the linear
continuation for arbitrary related results. -/
def Request (sourceStep : Step) (world localResources : Assertion GF Phase)
    (ext : ResultRel GF) (site : Site) (sim : Assertion GF Phase) (p : Position Phase)
    (admit : Position Phase → Source.Result → Source.Result → Prop := fun _ _ _ => True) : IProp GF :=
  iprop(∃ phase : Phase, ∃ ready : Example18.Pool, ∃ vt vs : Source.Result,
    ⌜Replay sourceStep p.slot p.source ready ∧
      site.callAt (p.after phase p.target ready) vt vs ∧ admit (p.after phase p.target ready) vt vs⌝ ∗
    Input sourceStep world localResources (p.after phase p.target ready) ∗
    ext p.slot vt vs ∗ Resume ext site p.slot sim)

/-- Local installed-table contract for functions whose substituted bodies
are immediate results. Lookup is source-indexed, and applying the bodies
transfers argument ownership to result ownership. -/
def Returning (target source : Program) (ext : ResultRel GF) (site : Site) (slot : Nat) : Prop :=
  ∀ fnS : Function, source site.name = some fnS →
    ∃ fnT : Function, target site.name = some fnT ∧ ∀ vt vs,
      ext slot vt vs ⊢ iprop(∃ rt : Source.Result, ∃ rs : Source.Result,
        ⌜fnT.apply vt = rt.toExpr ∧ fnS.apply vs = rs.toExpr⌝ ∗ ext slot rt rs)

/-- The filled body returns related results and its linear slot resources
at the actual let RHSs. The world is restored by the simulation's finish arm. -/
def BodyResult (ext : ResultRel GF) (site : Site) (slot : Nat)
    (localResources : Assertion GF Phase) (p : Position Phase) : IProp GF :=
  iprop(∃ rt : Source.Result, ∃ rs : Source.Result,
    ⌜p.slot = slot ∧ site.atRhs slot p.target p.source rt.toExpr rs.toExpr⌝ ∗
    ext slot rt rs ∗ localResources p)

/-- Source-indexed installed body relation for one let frame. Admission
can tie the resources' phase to the actual argument pair before dispatch.
The body proof is Iris-valued over the physical pools containing that frame. -/
def Installed (target source : Program) (world localResources : Assertion GF Phase)
    (ext : ResultRel GF) (site : Site) (slot : Nat)
    (admit : Position Phase → Source.Result → Source.Result → Prop) : Prop :=
  ∀ fnS : Function, source site.name = some fnS →
    ∃ fnT : Function, target site.name = some fnT ∧
      ∀ p vt vs, p.slot = slot → site.callAt p vt vs → admit p vt vs →
        ext slot vt vs ⊢ Sim (Activation.Step target) (Activation.Step source) world localResources
          (BodyResult ext site slot localResources) (site.bodyAt p (fnT.apply vt) (fnS.apply vs))

def identitySite (name : String) : Site :=
  ⟨name, some "returned", .var "returned", .var "returned"⟩

/-- This installed body performs the certified store and returns its actual argument. -/
def storeThenReturn (parameter : String) (loc : Location) (tag : Sparse.NumericTag)
    (value : Int) : OpenCall.Function :=
  ⟨parameter, OpenCall.seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer value])) (.var parameter)⟩


end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Guarded.External
