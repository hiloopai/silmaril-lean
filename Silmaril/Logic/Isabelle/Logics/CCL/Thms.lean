module

public import Silmaril.Logic.Isabelle.Logics.CCL.Defs
public import Silmaril.Logic.Isabelle.Logics.CCL.Observation.Thms

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.CCL

open CategoryTheory
universe u

theorem derives_iff (Γ : List FOL.Seq) (j : FOL.Seq) :
    system.derives Γ j ↔ (logic.{0} axioms).Derives Ground.signature
      (sentence '' {p | p ∈ Γ}) (sentence j) :=
  Ground.derives_iff system code Γ j

theorem modelExpansive : fromNative.{u}.ModelExpansive := Ground.modelExpansive system code

/-- Closed theories and encoded judgments with their canonical models. -/
noncomputable def fragmentIso : native.{u} ≅ Ground.fragment.{u} system code :=
  Ground.fragmentIso system code

/-- Restrict both sides to observations realized by the concrete semantics. -/
noncomputable def concreteIso : Ground.concrete.{u} sat ≅ Ground.concreteFragment.{u} code locallySound :=
  Ground.concreteIso code locallySound

theorem sat_iff (M : Model) (j : FOL.Seq) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence j) ↔ sat M j :=
  Ground.concrete_iff code locallySound M j

theorem axioms_ne_bot : axioms ≠ ⊥ := Ground.rules_ne_bot sentence (D := system) (.extra (.value (.bit true)))

theorem eval_iff (t : Term) (v : Value) :
    Eval t v ↔ (logic.{0} axioms).Derives Ground.signature ∅ (sentence (evaluation t v)) :=
  eval_derives_iff.trans (Ground.derives_empty_iff system code _)

theorem equality_iff (M : Model) (s t : Term) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence (Computational.seq (equal s t))) ↔
      Equiv s t :=
  (sat_iff M _).trans (valid_equal M s t)

theorem order_iff (M : Model) (s t : Term) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence (Computational.seq (po s t))) ↔
      Below s t :=
  (sat_iff M _).trans (valid_po M s t)

theorem observational_iff (M : Model) (s t : Term) :
    ((rooms.{u} axioms).obj Ground.signature).Sat (expand M) (sentence (Computational.seq (equal s t))) ↔
      ∀ b : Body, ∀ c, Terminates (b.call c s) ↔ Terminates (b.call c t) :=
  (equality_iff M s t).trans contextual_eq_iff

end Silmaril.Logic.Isabelle.Logics.CCL
