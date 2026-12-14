module

public import Silmaril.Calculi.Forth.Premonoidal.Recursive.Kleisli.Defs

public section
namespace Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
open Typed Concrete CategoryTheory CategoryTheory.Limits

variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T} {o : Shape T}
  {m : Type → Type} [Monad m] [LawfulMonad m]

theorem inject_of {R : K m} (f : (space S sig o m).pt ⟶ R)
    (q : Point S sig o) (x : Stack S q.input) :
    ((space S sig o m).inj q ≫ f).of x = f.of (⟨q, x⟩ : Live S sig o) := by
  rw [Kleisli.Type.comp_of_eq_kleisliRight]
  exact pure_bind _ _

theorem dispatch_fac (Y : Space S sig ((stackLayout S).lift (J m)) o) (q : Point S sig o) :
    (space S sig o m).inj q ≫ dispatch Y = Y.inj q := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  exact inject_of (dispatch Y) q x

theorem dispatch_uniq (Y : Space S sig ((stackLayout S).lift (J m)) o)
    (f : (space S sig o m).pt ⟶ Y.pt)
    (h : ∀ q, (space S sig o m).inj q ≫ f = Y.inj q) : f = dispatch Y := by
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  change Live S sig o at x
  obtain ⟨q, y⟩ := x
  rw [← inject_of f q y, h]
  rfl

variable {d : Dictionary A N P} (M : Model S ((stackLayout S).lift (J m)))
  (b : Bodies S sig d) (hx : IsColimit (space S sig o m))

theorem body_of :
    ⇑(body M b hx ≫ (Kleisli.Type.coprodIsoSum m _ _).hom).of = next M b := by
  funext x
  change Live S sig o at x
  obtain ⟨q, y⟩ := x
  rw [← inject_of _ q y, ← Category.assoc, enter, row_comp]
  simp only [Category.assoc, Kleisli.Type.inl_coprodIsoSum_hom,
    Kleisli.Type.inr_coprodIsoSum_hom]
  have hj (p : Point S sig o) : (space S sig o m).inj p ≫
      (Kleisli.Type.binaryCofan m (((stackLayout S).lift (J m)).obj o)
        (space S sig o m).pt).inr = jump p := by
    apply Kleisli.hom_ext
    apply ConcreteCategory.coe_ext
    funext z
    exact inject_of _ p z
  erw [funext hj]
  rfl

theorem closed_of [Elgot.Iterate m] {ws : Code A N P} {i : Shape T}
    (f : HasType S sig ws i o) (x : Stack S i) :
    (closed M b hx f).of x = Elgot.iter (next M b) ⟨point f .stop, x⟩ := by
  unfold closed
  rw [inject_of, Kleisli.Type.iterate_of, body_of]
  rfl

end Silmaril.Calculi.Forth.Premonoidal.Recursive.Proofs
