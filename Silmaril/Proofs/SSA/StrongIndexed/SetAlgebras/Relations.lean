module

public import Silmaril.SSA.StrongIndexed.SetAlgebras.Defs

public section

namespace Silmaril.SSA.StrongIndexed.SetAlgebras.Proofs

open CategoryTheory Limits
open _root_.SSA (Alg)
open _root_.SSA.TypeMonad

universe u
variable {T : CategoryTheory.Monad (Type u)} {J : Type u} [SmallCategory J] (D : J ⥤ Alg T)

theorem gen_act (j : J) (t : T.obj (D.obj j).carrier) :
    gen D j ((D.obj j).act t) = (presented D).act (fmap T (gen D j) t) := by
  refine (Alg.Pres.mk_rel (Rel.act (D := D) j t)).trans ?_
  rw [Alg.Hom.free_apply, fmap_fmap]
  rfl

theorem respects (s : Cocone D) (a b : T.obj (Gen D)) (e : Rel D a b) :
    s.pt.lift (values D s) a = s.pt.lift (values D s) b := by
  cases e with
  | act j t =>
    rw [Alg.lift_eta, Alg.lift_apply, fmap_fmap]
    exact (s.ι.app j).map_act t
  | map f x =>
    rw [Alg.lift_eta, Alg.lift_eta]
    exact Alg.Hom.congr_apply (s.w f) x

end Silmaril.SSA.StrongIndexed.SetAlgebras.Proofs
