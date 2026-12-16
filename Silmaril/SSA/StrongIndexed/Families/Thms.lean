module

public import Silmaril.SSA.StrongIndexed.Families.Defs
public import Silmaril.SSA.Krishnaswami.Model.KleisliModel.Thms

/-!
# Kleisli models over families of sets

New general-base instances of Neel Krishnaswami's §8.10 construction.
In particular, a pair of strong Elgot monads on Set gives a two-sided
EEC† model on Set × Set.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.Families

open CategoryTheory MonoidalCategory
open _root_.SSA

universe u v w
variable {ι : Type w} {V : ι → Type u} [∀ i, Category.{v} (V i)]
  [∀ i, CartesianMonoidalCategory (V i)] [∀ i, Distributive (V i)]

/-- Componentwise comparison, also applicable to the dual family. -/
def equivalence (M : ∀ i, Model (V i)) (T : ∀ i, StrongElgotMonad (V i))
    (e : ∀ i, (M i).Kd.Equiv (T i).toIndexedElgotFreyd.toIndexedFreyd) :
    (model M).Kd.Equiv (elgot T).toIndexedElgotFreyd.toIndexedFreyd where
  fwd {Δ A} f i := (e i).fwd (Δ := Δ i) (A := A i) (f i)
  inv {Δ A} f i := (e i).inv (Δ := Δ i) (A := A i) (f i)
  inv_fwd f := funext fun i => (e i).inv_fwd (f i)
  fwd_inv f := funext fun i => (e i).fwd_inv (f i)
  fwd_reidx u f := funext fun i => (e i).fwd_reidx (u i) (f i)
  fwd_pure f := funext fun i => (e i).fwd_pure (f i)
  fwd_bind f g := funext fun i => (e i).fwd_bind (f i) (g i)
  fwd_case f g := funext fun i => (e i).fwd_case (f i) (g i)

variable (T : ι → StrongElgotMonad (Type u))

noncomputable def setModel := model (fun i => KleisliModel.model (T i).toMonad)

noncomputable def directEquiv :
    (setModel T).Kd.Equiv (elgot T).toIndexedElgotFreyd.toIndexedFreyd :=
  equivalence _ T (fun i => KleisliModel.kdEquivElgot (T i))

noncomputable def labelEquiv :
    (setModel T).Kl.Equiv (elgot T).toIndexedElgotFreyd.toIndexedFreyd :=
  equivalence (fun i => (KleisliModel.model (T i).toMonad).dual) T
    (fun i => KleisliModel.klEquivElgot (T i))

/-- No algebra presentation or colimit hypothesis is required for this class of monads. -/
noncomputable def setElgotModel : ElgotModel (ι → Type u) where
  toModel := setModel T
  itD := IterOn.ofEquiv (elgot T).toIndexedElgotFreyd (directEquiv T)
  itL := IterOn.ofEquiv (elgot T).toIndexedElgotFreyd (labelEquiv T)

variable {Δ A B : ι → Type u}

theorem direct_iter (g : (setModel T).Kd.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (directEquiv T).fwd ((setElgotModel T).itD.iter g) =
      (elgot T).toIndexedElgotFreyd.iter ((directEquiv T).fwd g) :=
  (directEquiv T).fwd_inv _

theorem label_iter (g : (setModel T).Kl.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (labelEquiv T).fwd ((setElgotModel T).itL.iter g) =
      (elgot T).toIndexedElgotFreyd.iter ((labelEquiv T).fwd g) :=
  (labelEquiv T).fwd_inv _

end Silmaril.SSA.StrongIndexed.Families
