module

public import Silmaril.SSA.StrongIndexed.Realization.Defs
import Silmaril.Proofs.SSA.StrongIndexed.Realization.Algebras
import Silmaril.Proofs.SSA.StrongIndexed.Realization.Canonical

/-!
# The two-sided Kleisli model over a distributive base

Generalization of Neel Krishnaswami's `notes/proofs.md` §8.10.
The comparison with the free algebra is an isomorphism. The inherited
iteration operates on the two fragments independently.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open _root_.SSA (Model Distributive StrongMonad StrongElgotMonad ElgotModel IterOn)
open scoped _root_.SSA

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable {M : Model V} {T : StrongMonad V} (H : Actions M T) {Δ A B : V}

theorem post_linear {P Q : Computation M} (f : P ⟶ Q) :
    T.map (post M f) ≫ H.act Q = H.act P ≫ post M f :=
  Proofs.post_linear H f

theorem comparison_f (A : V) :
    (comparison H A).f = T.map (M.inn A M.I) ≫ H.act (freeObj M A) :=
  Proofs.comparison_f H A

theorem comparison_unit (A : V) : T.unit A ≫ (comparison H A).f = M.inn A M.I :=
  Proofs.comparison_unit H A

theorem comparison_bind (f : Δ ⟶ T.obj A) (g : Δ ⊗ A ⟶ T.obj B) :
    M.Kd.bind (f ≫ (comparison H A).f) (g ≫ (comparison H B).f) =
      T.bind f g ≫ (comparison H B).f :=
  Proofs.comparison_bind H f g

/-- The two free objects are isomorphic *as algebras*. -/
theorem comparison_iso (h : HasFree H) (A : V) : IsIso (comparison H A) :=
  Proofs.comparison_iso H h A

/-- Comparison on represented carriers. -/
noncomputable def carrierIso (h : HasFree H) (A : V) : T.obj A ≅ M.hom M.I (M.cop A M.I) :=
  letI := comparison_iso H h A
  T.toMonad.forget.mapIso (asIso (comparison H A))

theorem carrierIso_hom (h : HasFree H) (A : V) :
    (carrierIso H h A).hom = (comparison H A).f := rfl

/-- Translate between maps in the algebra model and Kleisli maps. -/
noncomputable def algebraEquiv (h : HasFree H) : M.Kd.Equiv T.toIndexedFreyd where
  fwd {Δ A} f := f ≫ (carrierIso H h A).inv
  inv {Δ A} f := f ≫ (carrierIso H h A).hom
  inv_fwd f := by simp
  fwd_inv f := by erw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  fwd_reidx u f := Category.assoc _ _ _
  fwd_pure {Δ A} v := by
    change (v ≫ M.inn A M.I) ≫ (carrierIso H h A).inv = v ≫ T.unit A
    erw [← comparison_unit H A, ← carrierIso_hom H h]
    simp
  fwd_bind {Δ A B} f g := by
    change M.Kd.bind f g ≫ (carrierIso H h B).inv = T.bind _ _
    have k := comparison_bind H (f ≫ (carrierIso H h A).inv) (g ≫ (carrierIso H h B).inv)
    simpa [← carrierIso_hom H h] using congrArg (· ≫ (carrierIso H h B).inv) k
  fwd_case f g := Distributive.case_comp _ _ _

/-- Maps into the unused answer component are unique in every context. -/
@[instance_reducible] def trivialLabel (M : Model V) (Γ A : V) : Unique ((side M).Kl.Hom Γ A) where
  default := toUnit Γ ≫ M.bang _
  uniq f := M.top_ext f _

def doubleDirect (M : Model V) : (double M).Kd.Equiv M.Kd :=
  (side M).prodKdFst (side M).dual (trivialLabel M)

def doubleLabel (M : Model V) : (double M).Kl.Equiv M.Kd :=
  (side M).prodKlSnd (side M).dual (trivialLabel M)

section Elgot

variable (L : StrongElgotMonad V) (H : Actions M L.toStrongMonad) (h : HasFree H)

noncomputable def kdEquiv : (double M).Kd.Equiv L.toIndexedElgotFreyd.toIndexedFreyd :=
  (doubleDirect M).trans (algebraEquiv H h)

noncomputable def klEquiv : (double M).Kl.Equiv L.toIndexedElgotFreyd.toIndexedFreyd :=
  (doubleLabel M).trans (algebraEquiv H h)

/-- One EEC† model for both uses of the given strong Elgot monad. -/
noncomputable def realize : ElgotModel V where
  toModel := double M
  itD := IterOn.ofEquiv L.toIndexedElgotFreyd (kdEquiv L H h)
  itL := IterOn.ofEquiv L.toIndexedElgotFreyd (klEquiv L H h)

theorem realize_itD (g : (double M).Kd.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (kdEquiv L H h).fwd ((realize L H h).itD.iter g) =
      L.toIndexedElgotFreyd.iter ((kdEquiv L H h).fwd g) :=
  (kdEquiv L H h).fwd_inv _

theorem realize_itL (g : (double M).Kl.Hom (Δ ⊗ A) (B ⊕ₒ A)) :
    (klEquiv L H h).fwd ((realize L H h).itL.iter g) =
      L.toIndexedElgotFreyd.iter ((klEquiv L H h).fwd g) :=
  (klEquiv L H h).fwd_inv _

end Elgot

/-- Every EEC† model has contextual algebra structures for its own monad,
given by the ordinary comparison functor of the copower adjunction. -/
def canonical (M : Model V) : Actions M (direct M) where
  act P := (U M).map ((adjunction M).counit.app P)
  unit P := ((Monad.comparison (adjunction M)).obj P).unit
  assoc P := ((Monad.comparison (adjunction M)).obj P).assoc
  linear w := by exact Proofs.canonical_linear M w

theorem canonical_free (M : Model V) : HasFree (canonical M) where
  full f := Proofs.canonical_full M f
  contains A := ⟨freeObj M A, ⟨Iso.refl _⟩⟩

end Silmaril.SSA.StrongIndexed
