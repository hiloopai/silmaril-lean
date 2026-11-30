module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Positional.Capture.Institution.Thms

/-! # Semantic quotients for the captured comparisons -/

@[expose] public section

namespace Silmaril.Isotope.Institution.Acyclic.Captured

open CategoryTheory CategoryTheory.Limits
open Silmaril.Logic.Institution (Inst)
open Silmaril.SSA.LambdaRTL.Quotient

section Native

universe u v w x y h k

variable {V : Type x} {C : Type y} [Category.{h} V] [Category.{k} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]

-- The bundled institution records the maxima of the independent signature levels.
set_option linter.checkUnivs false in
/-- Ranked sentences modulo agreement of satisfaction in the coherent models. -/
noncomputable abbrev rankedSemanticInstitution :
    Inst.{max (u + 1) (v + 1) (w + 1), max u v w, max u v, 0, max u v x h k} :=
  Inst.quot (rankedInstitution.{u, v, w} J)

set_option linter.checkUnivs false in
/-- Native finite-exit sentences modulo agreement of satisfaction in the same models. -/
noncomputable abbrev finiteExitSemanticInstitution :
    Inst.{max (u + 1) (v + 1) (w + 1), max u v w, max u v, 0, max u v x h k} :=
  Inst.quot (finiteExitInstitution.{u, v, w} J)

end Native

variable {V C : Type 1} [Category.{0} V] [Category.{0} C]
  [CartesianMonoidalCategory V] [SymmetricCategory V]
  [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
  [HasFiniteCoproducts V] [HasFiniteCoproducts C]
  [DistributiveTensor V] [DistributivePremonoidalCategory C]
  [Iteration C] [ElgotCategory C] (J : V ⥤ C) [StrongElgotFreydCategory J]
  [FreydCategory.CentralUnit J]

noncomputable abbrev grammarSemanticInstitution : Inst.{1, 0, 0, 0, 1} :=
  Inst.quot (grammarInstitution J)

end Silmaril.Isotope.Institution.Acyclic.Captured
