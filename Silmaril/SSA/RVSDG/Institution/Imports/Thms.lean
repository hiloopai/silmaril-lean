module

public import Silmaril.SSA.RVSDG.Institution.Imports.Defs
public import Silmaril.SSA.RVSDG.Institution.Thms

/-!
# The RVSDG equation institution restricted to named imports

`Imports.inst` reindexes `Silmaril.SSA.RVSDG.Institution.inst` along
`Signature.toRVSDG`. Satisfaction (`Equation.satisfaction`) and equation
translation laws (`Equation.map_id`, `Equation.map_comp`) specialize the core
RVSDG theorems through `Signature.Hom.opcodeMap` without duplicating graph
evaluation proofs.
-/

public section

namespace Silmaril.SSA.RVSDG.Institution.Imports

open CategoryTheory Silmaril.Logic.Institution

universe u v w
variable {V S : Type u} {A B : Signature.{u, v} V S}

/-- Evaluating a model built with `Model.ofImports` at `A.call name` invokes the
callback registered for `name` directly without transport overhead. -/
@[simp] theorem Model.ofImports_run_call (A : Signature.{u, v} V S)
    (value : V → Type w) (state : S → Type w)
    (run : ∀ name : A.Name, Tuple (PortType.Val value state) (A.profile name).inputs →
      Tuple (PortType.Val value state) (A.profile name).outputs)
    (name : A.Name) (input : Tuple (PortType.Val value state) (A.profile name).inputs) :
    (Model.ofImports A value state run).run (A.call name) input = run name input := rfl

/-- Translating an equation along the identity import morphism leaves it unchanged. -/
@[simp] theorem Equation.map_id (e : Equation A) :
    Equation.map (𝟙 A) e = e :=
  Institution.Equation.map_id e

/-- Equation translation respects composition of import morphisms. -/
theorem Equation.map_comp {C : Signature.{u, v} V S} (f : A ⟶ B) (g : B ⟶ C)
    (e : Equation A) :
    Equation.map (f ≫ g) e = Equation.map g (Equation.map f e) :=
  Institution.Equation.map_comp (Signature.Hom.opcodeMap f) (Signature.Hom.opcodeMap g) e

/-- A translated equation holds in a target model precisely when the original holds
in its reduct, specializing `Institution.Equation.satisfaction` via `opcodeMap`. -/
theorem Equation.satisfaction (f : A ⟶ B) (e : Equation A) (m : Model.{u, v, w} B) :
    (Equation.map f e).Holds m ↔ e.Holds (reduct f m) :=
  Institution.Equation.satisfaction (Signature.Hom.opcodeMap f) e m

/-- Reindex the core RVSDG room functor along `Signature.toRVSDG`, inheriting its
equations, discrete models, and satisfaction condition. -/
@[expose] def inst (V S : Type u) :
    Inst.{max u (v + 1), max u v, max u v, max u v (w + 1), max u v (w + 1)} where
  Sign := Signature.{u, v} V S
  I := Signature.toRVSDG V S ⋙ (Institution.inst.{u, v, w} V S).I

end Silmaril.SSA.RVSDG.Institution.Imports
