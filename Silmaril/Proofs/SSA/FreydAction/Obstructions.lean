module

public import Silmaril.SSA.FreydAction.Base
import Silmaril.SSA.Isotope.LetIter.Categorical.LetEta.Thms
import Silmaril.SSA.Isotope.LetIter.Counterexample.Thms
import Silmaril.SSA.Isotope.LetIter.Counterexample.Diagonal.Thms

public section

namespace SSA.FreydAction.Proofs

open CategoryTheory Limits PremonoidalCategory
open scoped MonoidalCategory
open Silmaril.Isotope.LetIter.Semantics.Categorical

theorem not_all_distributive_representable :
    ¬ (∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      [HasFiniteCoproducts V] [HasFiniteCoproducts C]
      [DistributiveTensor V] [DistributivePremonoidalCategory C]
      (J : V ⥤ C) [DistributiveFreydCategory J],
      letI := nativeBase (V := V)
      ∃ F : Freyd.{0} V, Nonempty (Representation J F)) := by
  intro h
  apply closedLetEtaUnsound
  intro V C _ _ _ _ _ _ _ _ _ _ _ _ J _ τ _ M Φ _ _ t A d
  have := (distributive_iff J).1 (h J)
  have := centralUnit_of_tensor J
  exact denote_let_eta_of_centralUnit J M d

theorem not_all_centralUnit_associative :
    ¬ (∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
      [CartesianMonoidalCategory V] [SymmetricCategory V]
      [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
      (J : V ⥤ C) [FreydCategory J] [FreydCategory.CentralUnit J]
      (R : V) {A B : V} (f : J.obj A ⟶ J.obj B),
      act J (R ⊗ R) f ≫ J.map (α_ R R B).hom = J.map (α_ R R A).hom ≫ act J R (act J R f)) := by
  intro h
  apply not_centralUnitTransportedDiagonals
  intro V C _ _ _ _ _ _ J _ _ R
  have hc := (act_assoc_iff J R R).1 (fun f => h J R f)
  exact (FreydCategory.image_central J _).comp (IsCentral.inv _ hc)

end SSA.FreydAction.Proofs
