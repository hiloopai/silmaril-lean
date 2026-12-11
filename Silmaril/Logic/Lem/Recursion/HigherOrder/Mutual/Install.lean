module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Source
public import Silmaril.Logic.Lem.Recursion.Source.Symbols

/-! # Atomic installation of a proof-supplied group -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
open Core
open Elaboration (Scope World)

variable {w : World} {s : Scope} {ps xs : List String} {S : Signature ps.length xs.length}

/-- Both interpretations must solve the group at every instance.
The order may depend on the old model and type assignment. -/
structure Program (o : Origin w s ps xs S) where
  runtime : letI := w.types; ∀ δ, Descent o.bodies w.runtime δ
  generic : [TypeModel] → ∀ δ, Descent o.bodies w.model δ

namespace Origin
variable (o : Origin w s ps xs S)

def names (_o : Origin w s ps xs S) (k : Elaboration.Key) : Option (Elaboration.Entry S.fragment) :=
  (Source.index s xs k).map fun i => ⟨S.scheme i, .fn i⟩

theorem key_of_names {k c} (h : o.names k = some c) : k = s.key (xs.get (S.slot c.2)) := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  have hkey := List.find?_some hi
  exact (eq_of_beq hkey).symm

def primitives (q : Program o) : Elaboration.Primitives w :=
  letI := w.types
  let v := model o.bodies w.runtime q.runtime
  { frag := S.fragment, symbolEq := S.symbolEq, names := o.names
    fresh := fun _ c h => (o.key_of_names h).symm ▸ (o.fresh (S.slot c.2)).1
    unique := fun _ _ _ h k => (o.key_of_names h).trans (o.key_of_names k).symm
    reference := v, implementation := v, correct := rfl
    abstractModel := fun [_] => model o.bodies w.model q.generic }

theorem lookup (q : Program o) (i : Fin xs.length) :
    (w.install (o.primitives q)).lookup (s.key (xs.get i)) = some ⟨S.scheme i, .inr (.fn i)⟩ := by
  simp only [Elaboration.World.install, Elaboration.World.batch, primitives, names, o.slot, Option.map_some]
  rfl

theorem installed (q : Program o) :
    letI := w.types; ClosedTargets (sides o.bodies) (w.install (o.primitives q)).runtime :=
  letI := w.types
  (targets_iff _ _).mpr fun δ => (q.runtime δ).solves

theorem installed_generic {D : TypeModel} (q : Program o) :
    ClosedTargets (sides o.bodies) (@World.model (w.install (o.primitives q)) D) :=
  (targets_iff _ _).mpr fun δ => (q.generic δ).solves
end Origin

/-- Every original binding occurs in order, one per fresh slot. -/
def rules (t : Surface.Target) : Elaboration.Rules where
  target := t
  declaration v s d p after :=
    ∃ (w : World) (ts : Surface.Targets) (ps xs : List String) (S : Signature ps.length xs.length)
      (o : Origin w s ps xs S) (q : Program o),
      w.frame = v ∧ d.val = .value (.recursive ts (List.ofFn o.binding)) ∧ Elaboration.selected t ts = true ∧
      p = {values := xs} ∧ after = (w.install (o.primitives q)).frame

def Origin.install {t ts} {d : Surface.Decl} (o : Origin w s ps xs S) (q : Program o)
    (hr : w.rules = some (rules t)) (shape : d.val = .value (.recursive ts (List.ofFn o.binding)))
    (sel : Elaboration.selected t ts = true) :
    Elaboration.Installation w s d {values := xs} :=
  ⟨_, .install w (o.primitives q) (by simp [hr]),
    rules t, hr, w, ts, ps, xs, S, o, q, rfl, shape, sel, rfl, rfl⟩

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual
