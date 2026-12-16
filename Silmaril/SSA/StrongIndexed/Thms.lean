module

public import Silmaril.SSA.StrongIndexed.Defs
import Silmaril.Proofs.SSA.StrongIndexed.Identification

/-!
# Identifying the indexed structures, including iteration

Neel Krishnaswami's *ssa-v2*, `notes/proofs.md` §8.2–3 and §10 item 2.
The equalities compare structures over any distributive cartesian base.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed

open CategoryTheory MonoidalCategory
open _root_.SSA (Model ElgotModel Distributive StrongElgotMonad IterOn ElgotFreyd)
open scoped _root_.SSA

universe u v
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
variable (M : Model V) {Δ A B : V}

/-- Cocurrying and composition in the model are monadic sequencing with a parameter. -/
theorem bind_eq (f : M.Kd.Hom Δ A) (g : M.Kd.Hom (Δ ⊗ A) B) :
    M.Kd.bind f g = (direct M).bind f g :=
  Proofs.bind_eq M f g

theorem label_bind_eq (f : M.Kl.Hom Δ A) (g : M.Kl.Hom (Δ ⊗ A) B) :
    M.Kl.bind f g = (label M).bind f g :=
  bind_eq M.dual f g

theorem freyd_eq : (direct M).toFreyd = M.Kd.toFreyd :=
  Proofs.freyd_eq M

/-- All five operations agree, including case analysis and abort. -/
theorem direct_eq : (direct M).toIndexedFreyd = M.Kd := by
  rw [(direct M).toIndexedFreyd_eq, freyd_eq, M.Kd.toFreyd_toIndexed]

theorem label_eq : (label M).toIndexedFreyd = M.Kl :=
  direct_eq M.dual

/-- Recover ordinary dagger at the terminal context from a parameterized iterator. -/
@[implicit_reducible] def withIteration (it : IterOn M.Kd) : StrongElgotMonad V where
  toStrongMonad := direct M
  dagger := (M.Kd.withIter it).dagger
  fixpoint := by exact Proofs.fixpoint M it
  naturality := by exact Proofs.naturality M it
  codiagonal := by exact Proofs.codiagonal M it
  uniformity := by exact Proofs.uniformity M it
  strength Δ _ _ f := by exact Proofs.dagger_strength M it Δ f

theorem withIteration_freyd (it : IterOn M.Kd) :
    (withIteration M it).toElgotFreyd = (M.Kd.withIter it).toElgotFreyd :=
  ElgotFreyd.ext_heq (freyd_eq M) HEq.rfl

theorem withIteration_eq (it : IterOn M.Kd) :
    (withIteration M it).toIndexedElgotFreyd = M.Kd.withIter it := by
  rw [(withIteration M it).toIndexedElgotFreyd_eq, withIteration_freyd,
    (M.Kd.withIter it).toElgotFreyd_toIndexed]

/-- The two operators may be chosen independently. -/
abbrev directElgot (N : ElgotModel V) := withIteration N.toModel N.itD
abbrev labelElgot (N : ElgotModel V) := directElgot N.dual

theorem directElgot_eq (N : ElgotModel V) : (directElgot N).toIndexedElgotFreyd = N.KD :=
  withIteration_eq N.toModel N.itD

theorem labelElgot_eq (N : ElgotModel V) : (labelElgot N).toIndexedElgotFreyd = N.KL :=
  directElgot_eq N.dual

/-- Use the indexed iterator of a strong Elgot monad on its underlying
indexed Freyd category. -/
def indexedIteration (L : StrongElgotMonad V) : IterOn L.toStrongMonad.toIndexedFreyd where
  iter := L.toIndexedElgotFreyd.iter
  reidx_iter := L.toIndexedElgotFreyd.reidx_iter
  iter_fix := L.toIndexedElgotFreyd.iter_fix
  iter_bind := L.toIndexedElgotFreyd.iter_bind
  iter_codiag := L.toIndexedElgotFreyd.iter_codiag
  iter_unif := L.toIndexedElgotFreyd.iter_unif

/-- The two formulations of the iteration hypothesis are equivalent.
Apply also to the dual model for the label fragment. -/
theorem iteration_iff :
    Nonempty (IterOn M.Kd) ↔ ∃ L : StrongElgotMonad V, L.toStrongMonad = direct M := by
  refine ⟨fun ⟨it⟩ => ⟨withIteration M it, rfl⟩, ?_⟩
  rintro ⟨L, h⟩
  rw [← direct_eq M, ← h]; exact ⟨indexedIteration L⟩

/-- The criterion in `notes/lambda-iter-and-eec.md` §5.3 is exactly the
existence of Krishnaswami's parameterized Elgot model on the same objects. -/
theorem elgotModel_iff :
    (∃ N : ElgotModel V, N.toModel = M) ↔
      (∃ L : StrongElgotMonad V, L.toStrongMonad = direct M) ∧
      (∃ L : StrongElgotMonad V, L.toStrongMonad = label M) := by
  rw [label, ← iteration_iff M, ← iteration_iff M.dual]
  exact ⟨fun ⟨N, h⟩ => h ▸ ⟨⟨N.itD⟩, ⟨N.itL⟩⟩,
    fun ⟨⟨d⟩, ⟨l⟩⟩ => ⟨⟨M, d, l⟩, rfl⟩⟩

end Silmaril.SSA.StrongIndexed
