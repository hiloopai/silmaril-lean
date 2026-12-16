module

public import Silmaril.SSA.GradedIteration.Filtration
public import Silmaril.SSA.Krishnaswami.Iter.Sem.Thms

public section

namespace Silmaril.Proofs.SSA.GradedIteration

open _root_.SSA _root_.SSA.GradedIteration
open CategoryTheory MonoidalCategory

universe u v w g
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Type g} [SemilatticeSup G] [OrderBot G] {S : Sig} {K : IndexedElgotFreyd.{w} V}
  (d : Grades S G) (F : Filtration K d.loop) (I : Interp S K)

theorem direct_sound (cost : ∀ f, F.allowed (d.cost f) (I.eop f)) {ε : Eff} {Γ : Ctx S} {A : S.Ty}
    (a : Tm S ε Γ A) : F.allowed (d.direct a) (I.interp a) := by
  induction a with
  | var | unit => exact F.pure _ _
  | pop _ _ h | inl _ h | inr _ h => exact F.bind h (F.pure _ _)
  | eop f _ h => exact F.sequence h (F.reidx _ (cost f))
  | let_ _ _ h k => exact F.sequence h k
  | pair _ _ h k => exact F.sequence h (F.bind (F.reidx _ k) (F.pure _ _))
  | letpair _ _ h k => exact F.sequence h (F.reidx _ k)
  | case _ _ _ h k l => exact F.sequence h (F.cases (F.mono le_sup_left k) (F.mono le_sup_right l))
  | abort _ h => exact F.bind h F.abort
  | iter _ _ h k => exact F.sequence h (F.iterate k)

end Silmaril.Proofs.SSA.GradedIteration
