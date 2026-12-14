module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Solutions.Thms
public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Framing
import Silmaril.Proofs.Calculi.Forth.Premonoidal.Kleisli.Agreement

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.SolutionProofs
open Typed Concrete CategoryTheory Data

variable {A P T : Type} {S : Spec A P T} {i o s : Shape T}
  {m : Type → Type} [Monad m] [LawfulMonad m]

local notation "L" => Layout.lift (stackLayout S) (J m)

private theorem ext_frame {g : (L).Arrow (i ++ s) (o ++ s)} {f : (L).Arrow i o}
    (he : ∀ (x : Stack S i) (y : Stack S s),
      g.of (append x y) = (fun z => append z y) <$> (show m (Stack S o) from f.of x)) :
    g = (L).frame s f := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  change Stack S (i ++ s) at x
  rw [← append_cut x, frame_append, he]

private theorem cast_val (e : i = o) (x : Stack S i) :
    (e ▸ x : Stack S o).val = x.val := by cases e; rfl

private theorem instantiate_at {ok : Effect T → Prop}
    (act : ∀ e, ok e → (L).Arrow e.input e.output)
    (hp : Profile ok i o) (a : Stack S hp.effect.input) (y : Stack S hp.tail)
    (x : Stack S i) (he : x.val = a.val ++ y.val) :
    ((L).instantiate act hp).of x =
      (fun z => (hp.output.symm ▸ append z y : Stack S o)) <$>
        (show m (Stack S hp.effect.output) from (act hp.effect hp.valid).of a) := by
  obtain ⟨e, h, u, rfl, rfl⟩ := hp
  have : x = append a y := Subtype.ext (he.trans (append_val _ _).symm)
  subst x
  exact frame_append u (act e h) a y

theorem frame_laws (t : A → Bool) (h : Prefix S m) : FrameLaws (model t h) where
  profile := by
    intro ok i o act hp s
    apply ext_frame
    intro x y
    obtain ⟨e, he, u, rfl, rfl⟩ := hp
    let hp : Profile ok (e.input ++ u) (e.output ++ u) := ⟨e, he, u, rfl, rfl⟩
    rw [← append_cut x]
    generalize cut e.input u x = pair
    obtain ⟨b, a⟩ := pair
    change ((L).instantiate act (hp.frame s)).of (append (append a b) y) =
      (fun z => append z y) <$> (show m _ from ((L).frame u (act e he)).of (append a b))
    rw [instantiate_at act (hp.frame s) a (append b y) _ (by simp), frame_append]
    dsimp only
    erw [Functor.map_map]
    congr 1
    funext z
    apply Subtype.ext
    change Stack S e.output at z
    simp only [cast_val, append_val]
    change (append z (append b y)).val = (z.val ++ b.val) ++ y.val
    simp
  lit a i s := by
    apply ext_frame (i := i) (o := S.lit a :: i)
    intro x y
    rw [Concrete.Proofs.lit_of, Concrete.Proofs.lit_of, map_pure]
    rfl
  branch := by
    intro u ok i o f g s
    apply ext_frame (i := u :: i) (o := o)
    intro x y
    rw [branch_pop, branch_pop]
    change (if t x.pop.1.val then ((L).frame s f).of (append x.pop.2 y)
      else ((L).frame s g).of (append x.pop.2 y)) = _
    split <;> exact frame_append _ _ _ _

end Silmaril.Calculi.Forth.Premonoidal.Recursive.SolutionProofs
