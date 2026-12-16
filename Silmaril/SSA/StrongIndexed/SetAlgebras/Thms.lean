module

public import Silmaril.SSA.StrongIndexed.SetAlgebras.Defs
import Silmaril.Proofs.SSA.StrongIndexed.SetAlgebras.Relations

/-!
# Small limits and colimits for every monad on Set

New proofs of the facts in Neel Krishnaswami's *ssa-v2*,
`notes/proofs.md` §0.4 and §10 item 3. No rank or preservation
assumption on the endofunctor is needed.
-/

@[expose] public section

namespace Silmaril.SSA.StrongIndexed.SetAlgebras

open CategoryTheory Limits
open _root_.SSA (Alg)

universe u
variable {T : CategoryTheory.Monad (Type u)} {J : Type u} [SmallCategory J] (D : J ⥤ Alg T)

/-- The class of each generator in the quotient. -/
noncomputable def injection (j : J) : D.obj j ⟶ presented D :=
  ⟨gen D j, by exact Proofs.gen_act D j⟩

/-- The equations for arrows make the inclusions a cocone. -/
noncomputable def cocone : Cocone D where
  pt := presented D
  ι := {
    app := injection D
    naturality := fun _ _ f => Alg.Hom.ext' fun a => Alg.Pres.mk_rel (Rel.map f a) }

/-- The free extension descends through the congruence. -/
noncomputable def desc (s : Cocone D) : presented D ⟶ s.pt :=
  Alg.Pres.desc (s.pt.lift (values D s)) (by exact Proofs.respects D s)

theorem desc_gen (s : Cocone D) (j : J) (a : (D.obj j).carrier) :
    (desc D s).toFun (gen D j a) = (s.ι.app j).toFun a :=
  Alg.lift_eta s.pt (values D s) ⟨j, a⟩

/-- The universal property holds for the whole diagram, including an empty one. -/
noncomputable def isColimit : IsColimit (cocone D) where
  desc := desc D
  fac s j := Alg.Hom.ext' (desc_gen D s j)
  uniq s _ h := Alg.Pres.hom_ext fun ⟨j, a⟩ =>
    (Alg.Hom.congr_apply (h j) a).trans (desc_gen D s j a).symm

variable (T)

/-- Arbitrary small colimits in the original algebra category. -/
theorem cocomplete : HasColimitsOfSize.{u, u} (Alg T) :=
  ⟨fun _ _ => ⟨fun D => ⟨⟨cocone D, isColimit D⟩⟩⟩⟩

theorem em_cocomplete : HasColimitsOfSize.{u, u} T.Algebra :=
  letI := cocomplete T
  Adjunction.has_colimits_of_equivalence (equivalence T).inverse

/-- Limits are created on the underlying sets. -/
theorem em_complete : HasLimitsOfSize.{u, u} T.Algebra :=
  ⟨fun _ _ => ⟨fun D => Monad.hasLimit_of_comp_forget_hasLimit D⟩⟩

theorem complete : HasLimitsOfSize.{u, u} (Alg T) :=
  letI := em_complete T
  Adjunction.has_limits_of_equivalence (equivalence T).functor

/-- The free functor preserves all small colimits, in particular coproducts. -/
theorem free_preserves : PreservesColimitsOfSize.{u, u} (free T) := by
  change PreservesColimitsOfSize.{u, u} (T.free ⋙ (equivalence T).inverse)
  let _ := T.adj.isLeftAdjoint
  infer_instance

/-- Homomorphisms between free algebras are precisely Kleisli maps. -/
def freeHomEquiv (X Y : Type u) : Alg.Hom (Alg.free T X) (Alg.free T Y) ≃ (X → T.obj Y) where
  toFun f x := f (_root_.SSA.TypeMonad.eta T X x)
  invFun g := (Alg.free T Y).lift g
  left_inv f := Alg.lift_eta_comp f
  right_inv g := funext fun x => Alg.lift_eta (Alg.free T Y) g x

end Silmaril.SSA.StrongIndexed.SetAlgebras
