module

public import Silmaril.Logic.Institution.Syntactic.Thms

@[expose] public section

/-! # A room restricted to the image of an encoding -/

namespace Silmaril.Logic.Isabelle.Logics.Image

open CategoryTheory Institution

universe w m

variable {J : Type w} {N : Type m} {R : Room.{w, m, m}}

/-- Satisfaction restricted to a specified set of sentences and model objects.
Only identity model morphisms are retained. -/
def room (R : Room.{w, m, m}) (F : Set R.Sen) (X : Set R.Mod) : Room.{w, m, m} :=
  ⟨↥F, Cat.of (Discrete ↥X), fun M p => R.Sat M.as.val p.val⟩

/-- Independent native satisfaction with discrete models. -/
def native (sat : N → J → Prop) : Room.{w, m, m} :=
  ⟨J, Cat.of (Discrete N), fun M p => sat M.as p⟩

/-- Pass from two embeddings and pointwise adequacy to an isomorphism.
The inverses are defined on the images, never on arbitrary target syntax or models. -/
noncomputable def iso (sat : N → J → Prop) (a : J ↪ R.Sen) (e : N ↪ R.Mod)
    (adequate : ∀ M p, R.Sat (e M) (a p) ↔ sat M p) :
    native sat ≅ room R (Set.range a) (Set.range e) :=
  let s := Equiv.ofInjective a a.injective
  let t := Equiv.ofInjective e e.injective
  { hom :=
      { sen := s
        mod := Discrete.functor fun M => Discrete.mk (t.symm M)
        sat M p := by
          change R.Sat M.as.val (a p) ↔ sat (t.symm M.as) p
          exact (iff_of_eq (congrArg (fun x => R.Sat x.val (a p)) (t.apply_symm_apply M.as))).symm.trans
            (adequate _ _) }
    inv :=
      { sen := s.symm
        mod := Discrete.functor fun M => Discrete.mk (t M)
        sat M p := by
          change sat M.as (s.symm p) ↔ R.Sat (e M.as) p.val
          exact (adequate _ _).symm.trans
            (iff_of_eq (congrArg (fun x => R.Sat (e M.as) x.val) (s.apply_symm_apply p))) }
    hom_inv_id := Room.hom_ext (funext s.symm_apply_apply)
      (CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (t.symm_apply_apply M.as))
        (fun _ _ _ => Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _))
    inv_hom_id := Room.hom_ext (funext s.apply_symm_apply)
      (CategoryTheory.Functor.ext (fun M => congrArg Discrete.mk (t.apply_symm_apply M.as))
        (fun _ _ _ => Subsingleton.elim (h := Discrete.instSubsingletonDiscreteHom _ _) _ _)) }

end Silmaril.Logic.Isabelle.Logics.Image
