module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses.Thms
public import Silmaril.Logic.Lem.Pattern.Linker.Defs

/-! # A supplied group at the actual declaration job -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
open Core Reconstruction.Expression
open Elaboration (World Scope)
open Pattern.Linker (Imports Profile)

variable {w : World} {s : Scope} {bs : List Source.Binding} {ps xs : List String}
  {S : Signature ps.length xs.length} {e : Exports ps S}

/-- The profile is fixed by policy. Specialize the actual patterns in
the preceding frame and the namespace of this declaration. -/
structure Origin (P : Profile) (w : World) (s : Scope) (bs : List Source.Binding)
    (ps xs : List String) (S : Signature ps.length xs.length) (e : Exports ps S) where
  header : Header w s bs ps xs S e
  plain : ∀ x ∈ xs, s.visible.symbols.sources.lookup (s.key (Classes.Adapter.qualifiedTag x)) = none
  lib : Imports w.frame
  view : P.Evidence w.frame
  forms : Forms ps
  matrix : Matrix header (P.resolver view lib s.visible ps) forms

variable {P : Profile} (o : Origin P w s bs ps xs S e)

def Origin.premise (j : Fin bs.length) : Elaboration.DeclPremise w.frag :=
  let i := o.header.owner j
  let k := o.header.offset j
  ⟨s.visible, ps, Pattern.Source.premise ((o.matrix.arms i).sites (o.header.args.result i) k)
    (o.matrix.emitted i k)⟩

theorem Origin.checked : ∀ c ∈ List.ofFn o.premise, Elaboration.DeclPremise.Lowered (w := w) c := by
  intro c hc
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hc
  exact o.matrix.lowers _ _

/-- No operational termination premise is deduced from these equations. -/
structure Implementation where
  runtime : letI := w.types; Family.Solution e.instances o.matrix.bodies w.runtime
  generic : [TypeModel] → Family.Solution e.instances o.matrix.bodies w.model

variable (q : Implementation o)

def primitives : Elaboration.Primitives w :=
  letI := w.types
  o.header.slots.batchAt (G := e.fragment) (fun i => ⟨_, e.symbol i⟩) (fun c => c.2.val) (fun _ => rfl)
    (.ofDecidable fun σ => (inferInstance : DecidableEq {i // (e.sig i).scheme = σ}))
    q.runtime.model (fun [_] => q.generic.model)

theorem lookup (i) :
    (w.install (primitives o q)).lookup (s.key (xs.get i)) = some ⟨(e.sig i).scheme, .inr (e.symbol i)⟩ :=
  o.header.slots.batchAt_lookup _ _ _ _ _ _ i

theorem source_iff (v : @Model w.types e.fragment) : o.matrix.Solves v ↔ v = q.runtime.model :=
  (o.matrix.solves_iff v).trans (q.runtime.solves_iff v)

theorem installed : letI := w.types
    ClosedTargets (Family.sides e.instances o.matrix.bodies) (w.install (primitives o q)).runtime :=
  letI := w.types
  (o.matrix.targets_iff _).mpr ((source_iff o q _).mpr rfl)

theorem installed_generic {D : TypeModel} :
    ClosedTargets (Family.sides e.instances o.matrix.bodies) (@World.model (w.install (primitives o q)) D) :=
  (Family.targets_iff _ _ _).mpr q.generic.solves

/-- A different carrier interpretation needs its own justified views.
Syntactic agreement of the emitted bodies suffices for the same source law. -/
theorem generic_source_iff {D : TypeModel} {O : @Pattern.Observations D}
    {R : Pattern.Resolver (@World.model w D) ps.length} {X : Forms ps}
    (m : Matrix o.header R X) (same : m.bodies = o.matrix.bodies) (v : Model e.fragment) :
    m.Solves v ↔ v = q.generic.model := by
  rw [m.solves_iff, same]
  exact q.generic.solves_iff v

/-- All later scopes inherit the canonical keys and the closed comparisons. -/
theorem named {v : World} (tail : Elaboration.Extension (w.install (primitives o q)) v) (i) :
    v.lookup (s.key (xs.get i)) = some ⟨(e.sig i).scheme, tail.hom _ (.inr (e.symbol i))⟩ :=
  tail.lookup (lookup o q i)

theorem later {v : World} (tail : Elaboration.Extension (w.install (primitives o q)) v) :
    letI := w.types; ClosedTargets (o.matrix.sides tail.hom) (v.runtimeAt tail.types_eq) := by
  let _ := w.types
  apply (o.matrix.portable tail.hom _ (congrArg (Model.reduct Hom.left) tail.runtime_reduct)).mpr
  exact (source_iff o q _).mpr (congrArg (Model.reduct Hom.right) tail.runtime_reduct)

/-- The containing policy must justify every RHS, including shadowed rows. -/
inductive Step (P : Profile) (t : Surface.Target) : (f : Elaboration.Frame) → Scope →
    Surface.Decl → Elaboration.Publication → Elaboration.Frame → List (Elaboration.DeclPremise f.frag) → Prop where
  | group {w s bs ps xs S e d ts} (o : Origin P w s bs ps xs S e) (q : Implementation o)
      (shape : d.val = .value (.recursive ts bs)) (sel : Elaboration.selected t ts = true) :
      Step P t w.frame s d {values := xs} (w.install (primitives o q)).frame (List.ofFn o.premise)

def rules (t : Surface.Target) (P : Profile := .standard) : Elaboration.Rules where
  target := t
  basis D := { frag := Pattern.Primitives.fragment, symbolEq := Pattern.Primitives.symbolEq
               reference := @Pattern.Primitives.model D, abstractModel := fun [_] => Pattern.Primitives.model }
  declarationStep := Step P t

def install {t r ts d} (inc : Elaboration.Component (rules t P) r w.types) (hr : w.rules = some r)
    (shape : d.val = .value (.recursive ts bs)) (sel : Elaboration.selected t ts = true) :
    Elaboration.CheckedInstallation w s d {values := xs} :=
  Elaboration.Installation.step (.install w (primitives o q) (by simp [hr])) hr (List.ofFn o.premise)
    (inc.declarationStep _ _ _ _ _ _ (.group o q shape sel)) o.checked

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Clauses
