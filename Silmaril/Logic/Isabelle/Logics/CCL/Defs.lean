module

public import Silmaril.Logic.Isabelle.Logics.CCL.FirstOrder.Thms
public import Silmaril.Logic.Isabelle.Logics.Ground.Thms

/-! # Isabelle/CCL over the shared classical FOL judgments -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open CategoryTheory
universe u

abbrev code := FOL.code
def axioms : Isabelle.Axioms := Ground.axioms system code
abbrev inst := Isabelle.family.{u}.obj axioms
abbrev sentence := Ground.sentence code

/-- Retain every FOL rule on the very same sequents and ground codes. -/
def inclusion : FOL.system.Hom system := Computational.inclusion Extra

theorem fol_le : FOL.axioms ≤ axioms :=
  Ground.axioms_le inclusion (fun _ => rfl)

def fromFOL : FOL.inst.{u} ⟶ inst.{u} := Isabelle.family.{u}.map (homOfLE fol_le)

abbrev native := Ground.native.{u} system
abbrev fromNative : native.{u} ⟶ inst.{u} := Ground.fromNative system code

/-- The canonical Pure expansion of a concrete interpretation. -/
noncomputable def expand (M : Model) := Ground.expand.{u} system code (Ground.theoryOf locallySound M)

end Silmaril.Logic.Isabelle.Logics.CCL
