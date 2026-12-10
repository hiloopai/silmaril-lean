module

public import Silmaril.Logic.Isabelle.Logics.Ground.Translation.Thms
public import Silmaril.Logic.Isabelle.Logics.LCF.Induction.Thms

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open CategoryTheory
universe u

theorem derives_iff (Γ : List FOL.Seq) (j : FOL.Seq) :
    system.derives Γ j ↔ (logic.{0} axioms).Derives Ground.signature
      (sentence '' {p | p ∈ Γ}) (sentence j) :=
  Ground.derives_iff system code Γ j

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive system code

/-- The proof comparison commutes with inclusion of the FOL rules. -/
theorem fromFOL_natural :
    Ground.nativeMap.{u} inclusion ≫ fromNative = FOL.fromNative ≫ fromFOL :=
  Ground.fromNative_natural inclusion (fun _ => rfl)

/-- The entire unfolded institution has strictly more signatures. -/
theorem not_iso_full : ¬ Nonempty (native.{u} ≅ inst.{u}) :=
  Ground.not_iso_full system axioms

/-- Closed theories and encoded judgments with their canonical models. -/
noncomputable def fragmentIso : native.{u} ≅ Ground.fragment.{u} system code :=
  Ground.fragmentIso system code

/-- Restrict both sides to observations realized by the concrete semantics. -/
noncomputable def concreteIso : Ground.concrete.{u} sat ≅ Ground.concreteFragment.{u} code locallySound :=
  Ground.concreteIso code locallySound

theorem sat_iff (M : Model) (j : FOL.Seq) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence j) ↔ sat M j :=
  Ground.concrete_iff code locallySound M j

/-- Compare every sequent with the existing unsorted first-order institution. -/
theorem sat_ufol_iff (M : Model) (j : FOL.Seq) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence j) ↔
      j.toUFOL.ValidIn (FOL.models.symm (firstOrder M)) :=
  (sat_iff M j).trans (FOL.validIn_toUFOL (FOL.models.symm (firstOrder M)) j).symm

private noncomputable def witness : FOL.Seq := judgment (.neg (.less (.bit true : Tm .void .tr) .uu))

private theorem added : system.derives [] witness := (Law.not_less_uu true).derives

private theorem refuted : ¬ witness.ValidIn Computational.constantModel :=
  fun h => h (fun _ => false) (fun _ a => (List.not_mem_nil a).elim) trivial

/-- The added theory has a theorem refuted by a nonempty FOL structure. -/
theorem fol_lt : FOL.axioms < axioms := Computational.proper witness added refuted

theorem fromFOL_not_isIso : ¬ IsIso fromFOL.{u} :=
  Ground.not_isIso_of_new_theorem (j := witness) rfl
    (fun d => refuted (FOL.sound d _ (by simp))) added

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  Ground.rules_ne_bot sentence (D := system) (.extra (.law (Law.minimal (.bit true : Tm .void .tr))
    (Γ := []) (.var (0 : Fin 1))))

theorem holds_iff (M : Model) {g} (p : Form g) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence (judgment p)) ↔
      ∀ ρ, holds M p ρ :=
  (sat_iff M _).trans (valid_iff M p)

end Silmaril.Logic.Isabelle.Logics.LCF
