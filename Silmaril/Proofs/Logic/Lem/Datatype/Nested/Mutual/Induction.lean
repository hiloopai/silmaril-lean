module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Model

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
open Core
open Positive.Branching (Labels)
variable {H : Header} {G : Group H} {L : Labels G nested} {D : TypeModel}
  (h : L.Realizes D) (ν : Sizes H.lengths) (δ : TyEnv H.params)

private theorem undo {V W : Fin H.params → Type} (σ : Shape.Sub H)
    (f : ∀ k, W k ≃ Tree L V (σ k)) {u v : Shape H} (a : u = v)
    (b : Shape.sub σ v = Shape.sub σ u) (t : Tree L W u) :
    b ▸ Tree.join σ f (Equiv.cast (congrArg (Tree L W) a) t) = Tree.join σ f t := by
  cases a; rfl

theorem expand_make (i : H.Index) (σ : Shape.Sub H) (c : G.Tag i)
    (xs : Curried.Args (arguments D ν δ σ) (L.args ν i c)) :
    expand h ν δ (.app i σ) (h.make ν (arguments D ν δ σ) i c xs) =
      .node i σ c (fun j => child h ν δ σ (slot L i c j) (xs j)) := by
  let f := fun k => expand h ν δ (σ k)
  refine (congrArg (Tree.join σ f) (member_make h ν (arguments D ν δ σ) i c xs)).trans ?_
  apply congrArg (Tree.node i σ c)
  funext j
  exact undo σ f (Shape.sub_id _).symm _ _

theorem inductionOn (P : Predicate D ν δ) (closed : Closed h ν δ P)
    (e : Shape H) (x : Val δ (e.type ν)) : P e x := by
  suffices ok : ∀ s t, P s ((expand h ν δ s).symm t) by
    simpa using ok e (expand h ν δ e x)
  intro s t
  induction t with
  | leaf k v => exact closed.1 k _
  | node i σ c ys ih =>
    let xs := fun j => (child h ν δ σ (slot L i c j)).symm (ys j)
    have eq : expand h ν δ (.app i σ) (h.make ν (arguments D ν δ σ) i c xs) = .node i σ c ys :=
      (expand_make h ν δ i σ c xs).trans
        (congrArg (Tree.node i σ c) (funext fun j => (child h ν δ σ _).apply_symm_apply (ys j)))
    rw [← eq]
    refine ((expand h ν δ (.app i σ)).symm_apply_apply _).symm ▸ ?_
    exact closed.2 i σ c xs (fun j => by simpa [rebase, xs] using ih j)

end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
