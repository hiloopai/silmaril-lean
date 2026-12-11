module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
open Tree
open Positive.Branching (Labels)
variable {H : Header} {G : Group H} {L : Labels G nested} {V W : Fin H.params → Type}
  (σ : Shape.Sub H) (f : ∀ k, W k ≃ Tree L V (σ k))

private theorem cut_cast {u s e : Shape H} (t : Tree L V u) (a : u = s) (b : s = Shape.sub σ e) :
    cut σ f e (a ▸ t) b = cut σ f e t (a.trans b) := by cases a; rfl

theorem cut_join {e : Shape H} (t : Tree L W e) : cut σ f e (join σ f t) rfl = t := by
  induction t with
  | leaf k x => rw [cut.eq_1]; exact congrArg (Tree.leaf k) ((f k).symm_apply_apply x)
  | node i xs c ys ih =>
    rw [cut.eq_1, join]
    apply congrArg (Tree.node i xs c)
    funext j
    exact (cut_cast σ f _ _ _).trans (ih j)

private theorem undo {u s : Shape H} (t : Tree L V u) (h : u = s) : h.symm ▸ (h ▸ t) = t := by cases h; rfl

theorem join_cut {s : Shape H} (t : Tree L V s) (e : Shape H) (h : s = Shape.sub σ e) :
    h.symm ▸ join σ f (cut σ f e t h) = t := by
  induction t generalizing e with
  | leaf k x =>
    cases e with
    | var => simp [cut, join]; exact undo _ _
    | app => cases h
  | node i xs c ys ih =>
    cases e with
    | var => simp [cut, join]; exact undo _ _
    | app l τ =>
      cases h
      exact congrArg (Tree.node i (fun k => Shape.sub σ (τ k)) c) (funext fun j => ih j _ (Shape.assoc σ τ _).symm)

end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
