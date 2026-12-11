module

public import Silmaril.Logic.Isabelle.Logics.LK.Completeness.Thms

/-! # LK interpretations with an arbitrary extensional description operator -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.LK.Description

open CategoryTheory
open LK0 (DescriptionModel)
universe u

noncomputable def expand (M : DescriptionModel) : ((rooms.{u} axioms).obj Ground.signature).Mod :=
  Ground.expand system code (Ground.theoryOf sound_descriptions M)

noncomputable def iso :
    Ground.concrete.{u} LK0.FirstOrder.valid ≅ Ground.concreteFragment.{u} code sound_descriptions :=
  Ground.concreteIso code sound_descriptions

/-- Equality of the descriptions of the empty predicate and the universal predicate. -/
def equation : Judgment := LK0.FirstOrder.seq (k := 0) [] [] [.eq (.the .bot) (.the ((LK0.ops 1).top))]

/-- On Booleans, the fallback distinguishes the two extensionally different
non-unique predicates. It is never consulted on a singleton. -/
noncomputable def varied : DescriptionModel :=
  ⟨Boundary.model false, fun p => by classical exact decide (p false)⟩

end Silmaril.Logic.Isabelle.Logics.LK.Description
