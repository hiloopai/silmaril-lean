module

public import Silmaril.Semantics.Brookes.Divergence.Simulation.Uniformity.Defs
import Silmaril.Semantics.Brookes.Divergence.Simulation.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity

open Silmaril.Semantics.Brookes.Divergence

universe u v w x y

variable {Store : Type u} {A : Type v} {B : Type w} {X : Type x}
  {p : Machine Store X A} {f : A → B}

theorem mapReturn_steps {x next : X} {label : Label Store} :
    (p.mapReturn f).Steps x label next ↔ p.Steps x label next := by
  cases h : p.inspect x <;> simp [Machine.mapReturn, Machine.Steps, h]

theorem mapReturn_returns {x : X} {b : B} :
    (p.mapReturn f).inspect x = .inl b ↔ ∃ a, p.inspect x = .inl a ∧ f a = b := by
  cases h : p.inspect x <;> simp [Machine.mapReturn, h]

theorem mappedPath {Z : Type y} {m : Machine Store Z B}
    {g : B → A} {start finish : Z × Store} {log : List (Machine.Move Store Z)}
    (h : (m.mapReturn g).Path start log finish) : m.Path start log finish := by
  induction h with
  | nil a => exact .nil a
  | cons hs hr _ ih => exact .cons (mapReturn_steps.mp hs) hr ih

end Silmaril.Proofs.Semantics.Brookes.Divergence.Simulation.Uniformity
