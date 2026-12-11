module

public import Silmaril.Calculi.ForspCategory.TreeInstitution.Defs

/-! # Relational observations of effectful Kleisli arrows -/

@[expose] public section
namespace Silmaril.Calculi.ForspCategory

open CategoryTheory Forsp Elgot
open scoped Elgot.Nondet

universe u

/-- A return predicate preserving pure and bind gives a functor into relations. -/
def relationsOf {m : Type → Type u} [Monad m] [LawfulMonad m]
    (R : ∀ {X : Type}, m X → X → Prop)
    (ret : ∀ {X : Type} (x y : X), R (pure x) y ↔ x = y)
    (bind : ∀ {X Y : Type} (t : m X) (k : X → m Y) y, R (t >>= k) y ↔ ∃ x, R t x ∧ R (k x) y) :
    KleisliCat m ⥤ RelCat where
  obj X := X
  map f := .ofRel {p | R (f p.1) p.2}
  map_id _ := RelCat.Hom.ext _ _ (Set.ext fun ⟨x, y⟩ => ret x y)
  map_comp f g := RelCat.Hom.ext _ _ (Set.ext fun ⟨x, y⟩ => bind (f x) g y)

def setRelations : KleisliCat SetM ⥤ RelCat :=
  relationsOf (fun t x => x ∈ₘ t) (fun _ _ => Nondet.mem_pure_iff.trans eq_comm)
    (fun _ _ _ => Nondet.mem_bind_iff)

variable {S D P W : Type}

/-- Follow any finite path of replies permitted by the primitive relation. -/
noncomputable def treeRelations (spec : PrimSpec S D P W) : KleisliCat (Open S D P W) ⥤ RelCat :=
  relationsOf (ForspITree.Returns spec) (fun _ _ => ForspITree.returns_ret)
    (fun _ k y => ForspITree.returns_bind k y)

/-- Read the shared equation/refinement sentence using the model's alphabet
and view, and a chosen observation of programs in the concrete alphabet. -/
def Model.holdsWith {A : Signature} (M : Model A)
    (obs : Program M.rules.quote M.D M.P → ForspTyped.Partial.Transformer M.S M.D M.P M.W) :
    Sentence A → Prop :=
  Silmaril.Logic.Institution.Observational.Sentence.Holds
    (fun p => {io : M.I × M.O | M.view.observe (obs (rename M.names p)) io.1 io.2})

end Silmaril.Calculi.ForspCategory
