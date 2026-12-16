module

public import Silmaril.SSA.HeapAccessible.Generators.Defs
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.CategoryTheory.Presentable.Finite

import Silmaril.Proofs.SSA.HeapAccessible.Generators

@[expose] public section

namespace Silmaril.SSA.HeapAccessible

open _root_.SSA _root_.SSA.Nom HeapSlice CategoryTheory Limits
variable {A H J : Type} [Nominal A H] [SmallCategory J] (F : J ⥤ Family A H)
variable [IsFiltered J] [DecidableEq A] [Infinite A] {i : J}

variable (s : Shape A H)

/-- A map from a tuple orbit into the colimit lifts once the support of its value has stabilized. -/
theorem probe_lifts (f : probe s ⟶ apex F) :
    ∃ (j : J) (g : probe s ⟶ F.obj j), f = g ≫ leg F j :=
  Proofs.probe_lifts F s f

omit [DecidableEq A] [Infinite A] in
theorem probe_eq_lifts (i : J) (f g : probe s ⟶ F.obj i) (e : f ≫ leg F i = g ≫ leg F i) :
    ∃ (j : J) (u : i ⟶ j), f ≫ F.map u = g ≫ F.map u :=
  Proofs.probe_eq_lifts F s i f g e

theorem probe_presentable : IsFinitelyPresentable.{0} (probe s) :=
  Proofs.probe_presentable s

/-- A small family of objects indexed by supported footprints and finite sets. -/
abbrev probes (A H : Type) [Nominal A H] : ObjectProperty (Family A H) :=
  ObjectProperty.ofObj (probe (A := A) (H := H))

end Silmaril.SSA.HeapAccessible
