module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Source

/-! # A proof-supplied installation of a monomorphic recursive binding -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder
open Core
open Elaboration (World Scope Publication)

variable {w : World} {s : Scope} {src : Source.Binding} {a b : Ty 0}

/-- The two interpretations of a linker world can differ. Certify
each against its own preceding imports. -/
structure Program (o : Origin w s src [] a b) where
  runtime : letI := w.types; ∀ δ, Descent o.body w.runtime δ
  generic : [TypeModel] → ∀ δ, Descent o.body w.model δ

namespace Origin
variable (o : Origin w s src [] a b)

def names (_o : Origin w s src [] a b) (k : Elaboration.Key) : Option (Elaboration.Entry (Spine.decl (.arr a b))) :=
  if k = s.key (Source.name src) then some ⟨_, .fresh⟩ else none

theorem key_of_names {k c} (h : o.names k = some c) : k = s.key (Source.name src) := by
  unfold names at h; split at h <;> simp_all

def fixedBody : Elaboration.FixedBody w (Spine.decl (.arr a b)) (.arr a b) :=
  ⟨.fresh, o.body⟩

def primitives (q : Program o) : Elaboration.Primitives w :=
  letI := w.types
  let v := table o.body w.runtime q.runtime
  { frag := Spine.decl (.arr a b), symbolEq := Elaboration.Single.symbolEq _, names := o.names
    fresh := fun _ _ h => (o.key_of_names h).symm ▸ o.fresh
    unique := fun _ _ _ h k => (o.key_of_names h).trans (o.key_of_names k).symm
    reference := v, implementation := v, correct := rfl
    abstractModel := fun [_] => table o.body w.model q.generic
    fixedBody? := some ⟨_, o.fixedBody⟩
    fixedLaw := by rintro _ ⟨⟩; exact (q.runtime Fin.elim0).equation }

theorem installed (q : Program o) :
    letI := w.types
    ClosedTargets (sides o.body) (w.install (o.primitives q)).runtime :=
  letI := w.types
  (targets_iff _ _).mpr fun δ => (q.runtime δ).equation

theorem installed_generic {D : TypeModel} (q : Program o) :
    ClosedTargets (sides o.body) (@Elaboration.World.model (w.install (o.primitives q)) D) :=
  (targets_iff _ _).mpr fun δ => (q.generic δ).equation

end Origin

/-- The opt-in declaration rule requires a typed reading of the
selected singleton and a proof of dependence before publication. -/
def rules (t : Surface.Target) : Elaboration.Rules where
  target := t
  declaration v s d p after :=
    ∃ (w : World) (src : Source.Binding) (ts : Surface.Targets) (a b : Ty 0)
      (o : Origin w s src [] a b) (q : Program o),
      w.frame = v ∧ d.val = .value (.recursive ts [src]) ∧ Elaboration.selected t ts = true ∧
      p = {values := [Source.name src]} ∧ after = (w.install (o.primitives q)).frame

def Origin.install {t ts} {d : Surface.Decl} (o : Origin w s src [] a b) (q : Program o)
    (hr : w.rules = some (rules t)) (shape : d.val = .value (.recursive ts [src]))
    (sel : Elaboration.selected t ts = true) :
    Elaboration.Installation w s d {values := [Source.name src]} :=
  ⟨_, .install w (o.primitives q) (by simp [hr]),
    rules t, hr, w, src, ts, a, b, o, q, rfl, shape, sel, rfl, rfl⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder
