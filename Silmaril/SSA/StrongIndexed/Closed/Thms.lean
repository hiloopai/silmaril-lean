module

public import Silmaril.SSA.StrongIndexed.Closed.Carriers
public import Silmaril.SSA.StrongIndexed.Isomorphism.Characterization
import Silmaril.Proofs.SSA.StrongIndexed.Closed.Comparison

/-!
# Kleisli models over closed bases

New solution of Neel Krishnaswami's *ssa-v2*, `notes/proofs.md` §8.10
and §10 item 1 under ordinary categorical hypotheses. The algebra
category needs coequalizers. Enrichment and the
contextual universal properties are constructed here.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Closed

open CategoryTheory MonoidalCategory Limits
open _root_.SSA (StrongMonad StrongElgotMonad Distributive ElgotModel)
open scoped _root_.SSA

universe u v
variable {V : Type (max u v)} [Category.{v} V] [CartesianMonoidalCategory V]
  [Distributive V] [MonoidalClosed V] [HasEqualizers V]

section Algebras

variable (T : StrongMonad V) [HasCoequalizers T.toMonad.Algebra]

/-- Transport the given operations along the free generator isomorphism. -/
noncomputable def actions : Actions (model T) T where
  act P := T.map (unitIso P).hom ≫ P.a ≫ (unitIso P).inv
  unit P := by
    erw [T.unit_map_assoc, StrongMonad.unit, P.unit_assoc, Iso.hom_inv_id]
  assoc P := by exact Proofs.action_assoc P
  linear w := by exact Proofs.action_linear w

/-- Recover the original Eilenberg–Moore algebra, including its action. -/
noncomputable def algIso (P : T.toMonad.Algebra) : (actions T).alg P ≅ P :=
  Monad.Algebra.isoMk (unitIso P) (by
    change T.map _ ≫ P.a = (T.map _ ≫ P.a ≫ (unitIso P).inv) ≫ (unitIso P).hom
    simp)

theorem hasFree : HasFree (actions T) :=
  Proofs.free_of_iso _ (algIso T) (fun _ => rfl)

/-- In particular the copower of the unit is free up to algebra isomorphism. -/
noncomputable def freeIso (A : V) : T.toMonad.free.obj A ≅ copower A (one T) :=
  letI := comparison_iso (actions T) (hasFree T) A
  asIso (comparison (actions T) A) ≪≫ algIso T _

end Algebras

variable (L : StrongElgotMonad V) [HasCoequalizers L.toMonad.Algebra]

/-- The algebra category paired with its dual, with both induced iterators. -/
noncomputable abbrev elgotModel := realize L (actions L.toStrongMonad) (hasFree L.toStrongMonad)

/-- Krishnaswami's Set existence theorem with a general closed value category. -/
theorem exists_elgotModel :
    ∃ (N : ElgotModel V) (eD : N.Kd.Equiv L.toIndexedElgotFreyd.toIndexedFreyd)
      (eL : N.Kl.Equiv L.toIndexedElgotFreyd.toIndexedFreyd),
      (∀ (Δ A B : V) (g : N.Kd.Hom (Δ ⊗ A) (B ⊕ₒ A)),
        eD.fwd (N.itD.iter g) = L.toIndexedElgotFreyd.iter (eD.fwd g)) ∧
      (∀ (Δ A B : V) (g : N.Kl.Hom (Δ ⊗ A) (B ⊕ₒ A)),
        eL.fwd (N.itL.iter g) = L.toIndexedElgotFreyd.iter (eL.fwd g)) :=
  (exists_elgotModel_iff L).mpr ⟨model L.toStrongMonad, actions L.toStrongMonad, hasFree L.toStrongMonad⟩

end Silmaril.SSA.StrongIndexed.Closed
