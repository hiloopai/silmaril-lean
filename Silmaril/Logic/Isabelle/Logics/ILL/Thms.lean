module

public import Silmaril.Logic.Isabelle.Logics.ILL.Defs
public import Silmaril.Logic.Isabelle.Logics.ILL.Inventory.Thms
public import Silmaril.Logic.Isabelle.Logics.ILL.Tensor.Thms
public import Silmaril.Logic.Isabelle.Logics.ILL.Substitution.Thms

/-! # Adequacy, concrete interpretations and strict separation of the two ILL objects -/

public section

namespace Silmaril.Logic.Isabelle.Logics.ILL

universe u

theorem axioms_ne_bot : axioms ≠ ⊥ :=
  Ground.rules_ne_bot sentence (D := system) (Step.identity .zero)

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive system code

theorem derives_iff (γ : List Judgment) (j : Judgment) :
    system.derives γ j ↔
      (logic.{0} axioms).Derives Ground.signature (sentence '' {p | p ∈ γ}) (sentence j) :=
  Ground.derives_iff system code γ j

theorem pure_sequent (g : Context) (a : Formula) :
    (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq g a)) :=
  (Ground.derives_empty_iff system code _).mp (arbitrary_sequent g a)

theorem pure_context_test :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.ctx [] [.atom 0])) :=
  fun d => cannot_forget_atom ((Ground.derives_empty_iff system code _).mpr d)

theorem invariant_expansion (p : Formula) (j : Judgment) :
    ((rooms.{u} axioms).obj Ground.signature).Sat
      (Ground.expand system code (Ground.theoryOf invariant_sound p)) (sentence j) ↔ invariant p j :=
  Ground.concrete_iff code invariant_sound p j

/-- No admitted model of the released theory can reproduce even the ordinary
sequent observations of any native separation model. -/
theorem no_matching_model (m : Model) (n : ((rooms.{u} axioms).obj Ground.signature).Mod) :
    ¬ ∀ g a, ((rooms.{u} axioms).obj Ground.signature).Sat n (sentence (.seq g a)) ↔
      sat m (.seq g a) :=
  fun h => no_resource_model m ((h [] .zero).mp
    (logic_sound.{u} _ _ _ _ (pure_sequent [] .zero) n (fun _ hh => False.elim hh)))

namespace Restricted

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive restricted code

theorem derives_iff (γ : List Judgment) (j : Judgment) :
    restricted.derives γ j ↔
      (logic.{0} axioms).Derives Ground.signature (sentence '' {p | p ∈ γ}) (sentence j) :=
  Ground.derives_iff restricted code γ j

theorem separation_iff (m : Model) (j : Judgment) :
    ((rooms.{u} axioms).obj Ground.signature).Sat
      (Ground.expand restricted code (Ground.theoryOf locallySound m)) (sentence j) ↔
      ∀ s ∈ obligations j, (Separation.baseInstitution.obj signature).Sat m s :=
  (Ground.concrete_iff code locallySound m j).trans (sat_iff m j)

theorem pure_not_zero :
    ¬ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (.seq [] .zero)) :=
  fun d => refute (no_resource_model tokens) ((Ground.derives_empty_iff restricted code _).mpr d)

theorem axioms_lt : axioms < ILL.axioms :=
  lt_of_le_of_ne (Ground.axioms_le inclusion (fun _ => rfl))
    (fun h => pure_not_zero (h.symm ▸ pure_sequent [] .zero))

end Restricted

end Silmaril.Logic.Isabelle.Logics.ILL
