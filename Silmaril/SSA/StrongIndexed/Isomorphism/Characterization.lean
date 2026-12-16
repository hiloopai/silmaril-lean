module

public import Silmaril.SSA.StrongIndexed.Isomorphism.Thms
public import Silmaril.SSA.StrongIndexed.Realization.Thms
import Silmaril.Proofs.SSA.StrongIndexed.Isomorphism.Transport

/-!
# Which monads have two-sided Kleisli models?

A criterion for the general-base question in Neel Krishnaswami's
`notes/proofs.md` §8.10 and §10 item 1. It suffices to present algebras
on one computation category, with fullness only on maps out of copowers
of its chosen unit. Conversely every realizing model gives such a presentation.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory
open _root_.SSA (Distributive Model StrongMonad StrongElgotMonad ElgotModel)
open scoped _root_.SSA

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (i : (direct M).toMonad ≅ T.toMonad)
  (hs : ∀ Γ A, (direct M).str Γ A ≫ i.hom.app (Γ ⊗ A) = Γ ◁ i.hom.app A ≫ T.str Γ A)

/-- Restrict the canonical algebra structures along the inverse monad map. -/
def pullback : Actions M T where
  act P := i.inv.app _ ≫ (canonical M).act P
  unit P := ((Monad.algebraFunctorOfMonadHom i.inv).obj ((canonical M).alg P)).unit
  assoc P := ((Monad.algebraFunctorOfMonadHom i.inv).obj ((canonical M).alg P)).assoc
  linear w := by exact Proofs.pullback_linear i hs w

theorem pullback_free : HasFree (pullback i hs) :=
  Proofs.pullback_free i _ (fun _ => rfl)

variable (M T)

/-- An indexed comparison is equivalent to an ordinary monad isomorphism
that respects strength. This also applies to labels by taking the dual. -/
theorem indexed_iff_iso : Nonempty (M.Kd.Equiv T.toIndexedFreyd) ↔
    ∃ j : (direct M).toMonad ≅ T.toMonad,
      ∀ Γ A, (direct M).str Γ A ≫ j.hom.app (Γ ⊗ A) = Γ ◁ j.hom.app A ≫ T.str Γ A :=
  ⟨fun ⟨e⟩ => ⟨monadIso e, monadIso_strength e⟩,
    fun ⟨j, h⟩ => ⟨algebraEquiv (pullback j h) (pullback_free j h)⟩⟩

theorem indexed_iff_algebras :
    Nonempty (M.Kd.Equiv T.toIndexedFreyd) ↔ ∃ H : Actions M T, HasFree H := by
  rw [indexed_iff_iso]
  exact ⟨fun ⟨j, h⟩ => ⟨_, pullback_free j h⟩,
    fun ⟨H, h⟩ => ⟨monadIso (algebraEquiv H h), monadIso_strength (algebraEquiv H h)⟩⟩

/-- Exact analogue of Krishnaswami's Set existence statement, characterized
over any distributive base. The right side involves neither iteration nor
an indexed equivalence. -/
theorem exists_elgotModel_iff (L : StrongElgotMonad V) :
    (∃ (N : ElgotModel V) (eD : N.Kd.Equiv L.toIndexedElgotFreyd.toIndexedFreyd)
      (eL : N.Kl.Equiv L.toIndexedElgotFreyd.toIndexedFreyd),
      (∀ (Δ A B : V) (g : N.Kd.Hom (Δ ⊗ A) (B ⊕ₒ A)),
        eD.fwd (N.itD.iter g) = L.toIndexedElgotFreyd.iter (eD.fwd g)) ∧
      (∀ (Δ A B : V) (g : N.Kl.Hom (Δ ⊗ A) (B ⊕ₒ A)),
        eL.fwd (N.itL.iter g) = L.toIndexedElgotFreyd.iter (eL.fwd g))) ↔
    ∃ (P : Model V) (H : Actions P L.toStrongMonad), HasFree H :=
  ⟨fun ⟨N, eD, _⟩ => ⟨N.toModel, (indexed_iff_algebras _ _).mp ⟨eD⟩⟩,
    fun ⟨_, H, h⟩ => ⟨realize L H h, kdEquiv L H h, klEquiv L H h,
      fun _ _ _ g => realize_itD L H h g, fun _ _ _ g => realize_itL L H h g⟩⟩

variable {M T} (e : M.Kd.Equiv T.toIndexedFreyd)
open CartesianMonoidalCategory

/-- A necessary base condition. Even without cartesian closure, every
object `T B` has an exponential by every `A` if `T` is realized. -/
def exponential (Γ A B : V) :
    (Γ ⊗ A ⟶ T.obj B) ≃ (Γ ⟶ M.hom M.I (M.pow A (M.cop B M.I))) :=
  ((componentIso e B).symm.homToEquiv).trans
    { toFun := M.cur
      invFun := fun f => M.comp (fst Γ A ≫ f) (snd Γ A ≫ M.ev A (M.cop B M.I))
      left_inv := M.cur_ev
      right_inv := M.cur_eta }

theorem exponential_natural {Δ Γ A B : V} (u : Δ ⟶ Γ) (f : Γ ⊗ A ⟶ T.obj B) :
    exponential e Δ A B (u ▷ A ≫ f) = u ≫ exponential e Γ A B f := by
  change M.cur ((u ▷ A ≫ f) ≫ _) = u ≫ M.cur (f ≫ _)
  erw [Category.assoc, M.reidx_cur]

end Silmaril.SSA.StrongIndexed
