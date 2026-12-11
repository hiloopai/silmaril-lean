module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family.Thms
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Written

/-! # Proof-supplied publication at the individual ordinary signatures -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family
open Core Reconstruction
open Elaboration (World Scope)

variable {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
  {e : Exports ps S} (o : Origin w s ps xs S e)

structure Implementation where
  runtime : letI := w.types; Solution e.instances o.bodies w.runtime
  generic : [TypeModel] → Solution e.instances o.bodies w.model

variable (q : Implementation o)

def primitives : Elaboration.Primitives w :=
  letI := w.types
  o.slots.batchAt (G := e.fragment) (fun i => ⟨_, e.symbol i⟩) (fun c => c.2.val) (fun _ => rfl)
    (.ofDecidable fun σ => (inferInstance : DecidableEq {i // (e.sig i).scheme = σ}))
    q.runtime.model (fun [_] => q.generic.model)

theorem lookup (i) :
    (w.install (primitives o q)).lookup (s.key (xs.get i)) = some ⟨(e.sig i).scheme, .inr (e.symbol i)⟩ :=
  o.slots.batchAt_lookup _ _ _ _ _ _ i

theorem installed : letI := w.types; ClosedTargets (sides e.instances o.bodies) (w.install (primitives o q)).runtime :=
  letI := w.types
  (targets_iff _ _ _).mpr q.runtime.solves

theorem installed_generic {D : TypeModel} :
    ClosedTargets (sides e.instances o.bodies) (@World.model (w.install (primitives o q)) D) :=
  (targets_iff _ _ _).mpr q.generic.solves

/-- Separate from automatic recognition. Every binding occurs once, in order. -/
def rules (t : Surface.Target) : Elaboration.Rules where
  target := t
  declaration v s d p after :=
    ∃ (w : World) (ts : Surface.Targets) (ps xs : List String) (S : Signature ps.length xs.length)
      (e : Exports ps S) (o : Origin w s ps xs S e) (q : Implementation o),
      w.frame = v ∧ d.val = .value (.recursive ts (List.ofFn o.binding)) ∧ Elaboration.selected t ts = true ∧
      p = {values := xs} ∧ after = (w.install (primitives o q)).frame

variable {t : Surface.Target} {ts : Surface.Targets} {d : Surface.Decl}
  (hr : w.rules = some (rules t)) (shape : d.val = .value (.recursive ts (List.ofFn o.binding)))
  (sel : Elaboration.selected t ts = true)

def install : Elaboration.Installation w s d {values := xs} :=
  ⟨_, .install w (primitives o q) (by simp [hr]),
    rules t, hr, w, ts, ps, xs, S, e, o, q, rfl, shape, sel, rfl, rfl⟩

/-- Record the exact trees used to form the equations. -/
inductive Reading (t : Surface.Target) : {w v : World} → Elaboration.Extension w v → (s : Scope) →
    (d : Surface.Decl) → Elaboration.Publication → (p : Whole.Plan d) → p.Trees w s → Prop where
  | group {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}
      {e : Exports ps S} (o : Origin w s ps xs S e) (q : Implementation o) {span ts}
      (hr : w.rules = some (rules t)) (sel : Elaboration.selected t ts = true) :
      Reading t (install (d := Source.Written.decl span ts (List.ofFn o.binding)) o q hr rfl sel).extension s
        (Source.Written.decl span ts (List.ofFn o.binding)) {values := xs} (Written.plan o) (Written.trees o)

def profile (t : Surface.Target) : Whole.Profile :=
  { Whole.Profile.ordinary with install := fun f s d p a => ∃ u, Reading t f s d p a u }

def alignment (t : Surface.Target) : Whole.Alignment (profile t) :=
  ⟨Whole.Alignment.ordinary.code, Whole.Alignment.ordinary.ok,
    fun {_ _ f s d p} x => Reading t f s d p x.plan x.trees⟩

def atDeclaration :
    {x : Whole.Installation (profile t).install (install o q hr shape sel).extension s d {values := xs} //
      (alignment t).install x} := by
  obtain ⟨span, node⟩ := d
  cases shape
  exact ⟨⟨Written.plan o, ⟨_, .group o q hr sel⟩, Written.trees o⟩, .group o q hr sel⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Family
