module

public import Silmaril.Logic.Isabelle.Logics.IFOL.Defs
public import Silmaril.Logic.Isabelle.Logics.FOL.Thms
import Silmaril.Proofs.Logic.Isabelle.Logics.IFOL.Basic

/-! # Quantifier order distinguishes two equality sequents -/

@[expose] public section

namespace Silmaril.Logic.Isabelle.Logics.IFOL

universe u

theorem locallySound : system.LocallySound FOL.Seq.ValidIn.{u} :=
  fun M r ps j h => FOL.locallySound M r ps j h.2

theorem all_ex_eq : IFOL.system.derives [] ⟨0, [], .all (.ex (.eq (.var 1) (.var 0)))⟩ :=
  Proofs.Logic.Isabelle.Logics.IFOL.all_ex_eq

theorem not_ex_all_eq : ¬ FOL.system.derives [] ⟨0, [], .ex (.all (.eq (.var 1) (.var 0)))⟩ :=
  Proofs.Logic.Isabelle.Logics.IFOL.not_ex_all_eq

/-- Ground instances of the object rules over the shared sequent coding. -/
def axioms : Isabelle.Axioms := Ground.axioms system FOL.code

abbrev inst := Isabelle.family.{u}.obj axioms

abbrev fromNative := Ground.fromNative.{u} system FOL.code

noncomputable abbrev fragmentIso := Ground.fragmentIso.{u} system FOL.code

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive system FOL.code

theorem derives_iff (Γ : List FOL.Seq) (j : FOL.Seq) :
    system.derives Γ j ↔ (Isabelle.logic.{0} axioms).Derives Ground.signature
      (FOL.sentence '' {p | p ∈ Γ}) (FOL.sentence j) :=
  Ground.derives_iff system FOL.code Γ j

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  Ground.rules_ne_bot FOL.sentence (show system.Instance .refl [] ⟨1, [], .eq (.var 0) (.var 0)⟩
    from ⟨by decide, .refl⟩)

theorem axioms_le_fol : axioms ≤ FOL.axioms :=
  Ground.axioms_le toFOL (fun _ => rfl)

open CategoryTheory in
def inclusion : inst.{u} ⟶ FOL.inst.{u} := Isabelle.family.map (homOfLE axioms_le_fol)

end Silmaril.Logic.Isabelle.Logics.IFOL
