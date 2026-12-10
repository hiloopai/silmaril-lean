module

public import Silmaril.Logic.Isabelle.Logics.ZF.Semantics.Thms

/-! # Isabelle/ZF as an extension of FOL -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.ZF

universe u

/-- Ground instances of the object rules over the shared sequent coding. -/
def axioms : Isabelle.Axioms := Ground.axioms system FOL.code

abbrev inst := Isabelle.family.{u}.obj axioms

abbrev fromNative := Ground.fromNative.{u} system FOL.code

noncomputable abbrev fragmentIso := Ground.fragmentIso.{u} system FOL.code

theorem derives_iff (Γ : List FOL.Seq) (j : FOL.Seq) :
    system.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (FOL.sentence '' {p | p ∈ Γ}) (FOL.sentence j) :=
  Ground.derives_iff system FOL.code Γ j

theorem fol_le_axioms : FOL.axioms ≤ axioms :=
  Ground.axioms_le ofFOL (fun _ => rfl)

open CategoryTheory in
def inclusion : FOL.inst.{u} ⟶ inst.{u} := Isabelle.family.map (homOfLE fol_le_axioms)

end Silmaril.Logic.Isabelle.Logics.ZF
