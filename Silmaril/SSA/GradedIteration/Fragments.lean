module

public import Silmaril.SSA.GradedIteration.Sound
public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Thms

/-!
# Graded direct and label fragments of EEC†

An EEC† model has two independently interpreted effects. Grade the direct
Kleisli hom on the return side and the dual Kleisli hom on the label side.
The two filtrations and instruction bounds need not agree.
-/

public section

namespace SSA.GradedIteration

open CategoryTheory MonoidalCategory
universe u v w g
variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
  {G : Type g} [SemilatticeSup G] [OrderBot G] {S : Sig} (d : Grades S G)
  {M : ElgotModel V} (I : EEC.Interp S M)

omit [OrderBot G] in
private theorem transport {K : IndexedElgotFreyd.{w} V} {c : ClosureOperator G}
    (F : Filtration K c) {q : G} {X Y X' Y' : V} (hx : X = X') (hy : Y = Y')
    {f : K.Hom X Y} {h : K.Hom X' Y'} (he : HEq f h) (hh : F.allowed q h) : F.allowed q f := by
  cases hx
  cases hy
  exact (eq_of_heq he).symm ▸ hh

theorem Grades.embedded_direct (F : Filtration M.KD d.loop)
    (cost : ∀ f, F.allowed (d.cost f) (I.toD.eop f)) {ε : Eff} {Γ : Ctx S} {A : S.Ty}
    (a : Tm S ε Γ A) :
    F.allowed (d.direct a) (X := I.ctx (EEC.ofCtx Γ)) (Y := I.vt (EEC.ofTy A)) (I.interpC a.E) :=
  transport F (I.ctx_toD Γ) (I.vt_toD A) (I.interpC_E a) (d.direct_sound F I.toD cost a)

theorem Grades.embedded_region (F : Filtration M.KL d.loop)
    (cost : ∀ f, F.allowed (d.cost f) (I.toL.eop f)) {Γ : Ctx S} {L : S.LTy} (r : Reg S Γ L) :
    F.allowed (d.control r) (I.kr (EEC.ofLTy L) r.toCmp) :=
  transport F (I.ctx_toL Γ) (I.car_toL L) (I.kr_toCmp r) (d.region_sound F I.toL cost r)

theorem Grades.embedded_label (F : Filtration M.KL d.loop)
    (cost : ∀ f, F.allowed (d.cost f) (I.toL.eop f)) {Γ : Ctx S} {L N : S.LTy} (t : Lbl S Γ L N) :
    F.allowed (d.control t) (I.kl (EEC.ofLTy L) (EEC.ofLTy N) t.toCmp) :=
  transport F (HEqC.tensor_eq (I.ctx_toL Γ) (I.car_toL N)) (I.car_toL L)
    (I.kl_toCmp t) (d.label_sound F I.toL cost t)

end SSA.GradedIteration
