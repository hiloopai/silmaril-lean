module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Defs
public import Silmaril.Semantics.Brookes.Divergence.Simulation.Defs
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Dispatch
import Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Mapping

public section

namespace Silmaril.Semantics.Brookes.Divergence

universe u v w c d x y

variable {Store : Type u} {A : Type v} {B : Type w} {Y : A → Type y}

/-- Binding an immediate return to a family adds one silent dispatch into
the selected member. Both simulations retain that member's store edges. -/
theorem Machine.compare_returning_bind (a : A) (branch : (a : A) → Machine Store (Y a) B)
    (entry : (a : A) → Y a) :
    let p := (Machine.returning a).bind (Machine.indexed branch) (fun a => ⟨a, entry a⟩)
    (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} p (branch a),
      ∃ k, sim.relates k (.inl ()) (entry a)) ∧
    (∃ sim : Machine.WeakSimulation.{u, w, _, _, 0} (branch a) p,
      ∃ k, sim.relates k (entry a) (.inl ())) :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.compare_returning_bind
    a branch entry

/-- Two controls already returning the same value have no remaining moves. -/
theorem Machine.compare_return_controls {X : Type x} {V : Type y}
    {p : Machine Store X B} {q : Machine Store V B} {x : X} {y : V} {b : B}
    (hp : p.inspect x = .inl b) (hq : q.inspect y = .inl b) :
    (∃ sim : Machine.WeakSimulation.{u, w, x, y, 0} p q, ∃ k, sim.relates k x y) ∧
    (∃ sim : Machine.WeakSimulation.{u, w, y, x, 0} q p, ∃ k, sim.relates k y x) :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.compare_return_controls hp hq

theorem Machine.map_return_iso {X : Type x} {C : Type c} (p : Machine Store X A) (f : A → C) :
    p.ControlIso (p.mapReturnForStructuralLaws f) (Equiv.refl X) f :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.map_return_iso p f

theorem Machine.parallel_map_return_iso {X : Type x} {V : Type y} {C : Type c} {D : Type d}
    (p : Machine Store X A) (q : Machine Store V B) (f : A → C) (g : B → D) :
    (p.parallel q).ControlIso ((p.mapReturnForStructuralLaws f).parallel (q.mapReturnForStructuralLaws g))
      (Equiv.refl (X × V)) (Prod.map f g) :=
  Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.parallel_map_return_iso p q f g

end Silmaril.Semantics.Brookes.Divergence
