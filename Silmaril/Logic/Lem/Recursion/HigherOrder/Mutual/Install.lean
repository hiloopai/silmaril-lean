module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Source
public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Batch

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

def Program.implementation {o : Origin w s ps xs S} (q : Program o) : Implementation w o.bodies :=
  letI := w.types
  ⟨fun δ => (q.runtime δ).solution, fun [_] δ => (q.generic δ).solution⟩

namespace Origin
variable (o : Origin w s ps xs S)

def slots {e : Exports ps S} (o : Origin w s ps xs S e) : Slots w xs.length :=
  ⟨fun i => s.key (xs.get i), o.slot, o.fresh⟩

def names (_o : Origin w s ps xs S) (k : Elaboration.Key) : Option (Elaboration.Entry S.fragment) :=
  _o.slots.names S k

theorem key_of_names {k c} (h : o.names k = some c) : k = s.key (xs.get (S.slot c.2)) :=
  o.slots.key_of_names S h

def primitives (q : Program o) : Elaboration.Primitives w := o.slots.primitives q.implementation

theorem lookup (q : Program o) (i : Fin xs.length) :
    (w.install (o.primitives q)).lookup (s.key (xs.get i)) = some ⟨S.scheme i, .inr (.fn i)⟩ :=
  o.slots.lookup q.implementation i

theorem installed (q : Program o) :
    letI := w.types; ClosedTargets (sides o.bodies) (w.install (o.primitives q)).runtime :=
  o.slots.installed q.implementation

theorem installed_generic {D : TypeModel} (q : Program o) :
    ClosedTargets (sides o.bodies) (@World.model (w.install (o.primitives q)) D) :=
  o.slots.installed_generic q.implementation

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
