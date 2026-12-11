module

public import Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Tree

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Proofs
variable {H : Header} {G : Group H} {s : Field H}

theorem valid_mono {u v : H.Atom → Bool} (h : ∀ a, u a → v a) (s : Field H) :
    valid u s → valid v s := by
  induction s with
  | atom a => exact h a
  | member _ => exact id
  | prod _ _ x y => exact fun e => Bool.and_eq_true_iff.mpr ⟨x (Bool.and_eq_true_iff.mp e).1, y (Bool.and_eq_true_iff.mp e).2⟩
  | list _ ih => exact ih

variable {V : H.Atom → Type} {A : Type}
  (C : H.Atom → Container) {test : H.Atom → Bool}
  (ok : Valid G test) (leaf : ∀ a, test a → V a ≃ (C a).Applied A)

theorem fill_split (t : G.Tree V s) (h : valid test s) :
    fill C ok leaf (split C ok leaf t h).1 (split C ok leaf t h).2 h = t := by
  induction t with
  | atom a x =>
    exact congrArg (Group.Tree.atom a) ((leaf a h).symm_apply_apply x)
  | node i c xs ih => exact congrArg (Group.Tree.node i c) (funext fun j => ih j (ok i c j))
  | pair _ _ l r => exact congrArg₂ Group.Tree.pair (l (Bool.and_eq_true_iff.mp h).1) (r (Bool.and_eq_true_iff.mp h).2)
  | many n _ ih => exact congrArg (Group.Tree.many n) (funext fun j => ih j h)

theorem split_fill (t : G.Tree (fun a => (C a).Shape) s) (xs : (paths C t).Index → A) (h : valid test s) :
    split C ok leaf (fill C ok leaf t xs h) h = ⟨t, xs⟩ := by
  induction t with
  | atom a v =>
    exact congrArg (Layer.atom C a) ((leaf a h).apply_symm_apply ⟨v, xs⟩)
  | node i c ts ih =>
    exact congrArg (Layer.node C i c) (funext fun j => ih j (fun p => xs ⟨j, p⟩) (ok i c j))
  | pair t u l r =>
    refine (congrArg₂ (Layer.pair C) (l (xs ∘ Sum.inl) (Bool.and_eq_true_iff.mp h).1)
      (r (xs ∘ Sum.inr) (Bool.and_eq_true_iff.mp h).2)).trans ?_
    exact congrArg (Sigma.mk _) (funext fun p => by cases p <;> rfl)
  | many n ts ih =>
    exact congrArg (Layer.many C n) (funext fun j => ih j (fun p => xs ⟨j, p⟩) h)

end Silmaril.Logic.Lem.Datatype.Positive.Polynomial.Proofs
