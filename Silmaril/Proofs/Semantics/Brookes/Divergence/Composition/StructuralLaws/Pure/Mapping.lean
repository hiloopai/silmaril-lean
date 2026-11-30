module

public import Silmaril.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure.Defs
import Silmaril.Semantics.Brookes.Divergence.Thms

public section

namespace Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure

open Silmaril.Semantics.Brookes.Divergence

universe u v w c d x y

variable {Store : Type u} {A : Type v} {B : Type w} {C : Type c} {D : Type d}
  {X : Type x} {Y : Type y}

theorem map_return_iso (p : Machine Store X A) (f : A → C) :
    p.ControlIso (p.mapReturnForStructuralLaws f) (Equiv.refl X) f where
  steps := by
    intro x x' label
    cases h : p.inspect x <;> simp [Machine.mapReturnForStructuralLaws, Machine.Steps, h]
  returns := by
    intro x c
    cases h : p.inspect x <;> simp [Machine.mapReturnForStructuralLaws, h]

theorem parallel_map_return_iso (p : Machine Store X A) (q : Machine Store Y B)
    (f : A → C) (g : B → D) :
    (p.parallel q).ControlIso ((p.mapReturnForStructuralLaws f).parallel (q.mapReturnForStructuralLaws g))
      (Equiv.refl (X × Y)) (Prod.map f g) where
  steps := by
    intro x y label
    change (p.parallel q).Steps x label y ↔ ((p.mapReturnForStructuralLaws f).parallel (q.mapReturnForStructuralLaws g)).Steps x label y
    have hp : p.Steps x.1 label y.1 ↔ (p.mapReturnForStructuralLaws f).Steps x.1 label y.1 :=
      (map_return_iso p f).steps x.1 y.1 label
    have hq : q.Steps x.2 label y.2 ↔ (q.mapReturnForStructuralLaws g).Steps x.2 label y.2 :=
      (map_return_iso q g).steps x.2 y.2 label
    rw [Machine.parallel_steps_iff, Machine.parallel_steps_iff, ← hp, ← hq]
  returns := by
    rintro ⟨x, y⟩ cd
    cases hp : p.inspect x <;> cases hq : q.inspect y <;>
      simp [Machine.parallel, Machine.mapReturnForStructuralLaws, hp, hq]

end Silmaril.Proofs.Semantics.Brookes.Divergence.Composition.StructuralLaws.Pure
