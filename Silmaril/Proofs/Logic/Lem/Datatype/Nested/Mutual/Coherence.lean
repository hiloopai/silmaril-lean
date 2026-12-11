module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Model

public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
open Core
open Positive.Branching (Labels)
variable {H : Header} {G : Group H} {L : Labels G nested} {V W X Y : Fin H.params → Type}
  (σ τ : Shape.Sub H) (f : ∀ k, W k ≃ Tree L V (σ k))
  (g : ∀ k, X k ≃ Tree L W (τ k)) (l : ∀ k, Y k ≃ Tree L V (Shape.sub σ (τ k)))

private theorem node_heq (i : H.Index) {u v : Shape.Sub H} (h : u = v) (c : G.Tag i)
    (xs : (j : G.Slot i c) → Tree L V (Shape.sub u (slot L i c j)))
    (ys : (j : G.Slot i c) → Tree L V (Shape.sub v (slot L i c j)))
    (e : ∀ j, HEq (xs j) (ys j)) : HEq (Tree.node i u c xs) (Tree.node i v c ys) := by
  cases h
  exact heq_of_eq (congrArg _ (funext fun j => eq_of_heq (e j)))

private theorem join_move {u v : Shape H} (a : u = v) (t : Tree L W u) :
    HEq (Tree.join σ f (a ▸ t)) (Tree.join σ f t) := by cases a; rfl

private theorem move {u v : Shape H} (a : u = v) (t : Tree L V u) : HEq (a ▸ t) t := by cases a; rfl

private theorem joins (eq : X = Y) (atLeaf : ∀ k x y, HEq x y → Tree.join σ f (g k x) = l k y)
    {e : Shape H} (t : Tree L X e) (u : Tree L Y e) (same : HEq t u) :
    HEq (Tree.join σ f (Tree.join τ g t)) (Tree.join (fun k => Shape.sub σ (τ k)) l u) := by
  subst Y
  cases eq_of_heq same
  clear same
  induction t with
  | leaf k x => exact heq_of_eq (atLeaf k x x .rfl)
  | node i xs c ys ih =>
    refine node_heq i (funext fun k => Shape.assoc σ τ (xs k)) c _ _ (fun j => ?_)
    exact (move _ _).trans ((join_move σ f _ _).trans ((ih j).trans (move _ _).symm))

variable (D : TypeModel) (ν : Sizes H.lengths) (δ : TyEnv H.params)

theorem denote_sub (e : Shape H) :
    (e.type ν).denote (arguments D ν δ σ) = ((Shape.sub σ e).type ν).denote δ := by
  induction e with
  | var => rfl
  | app i xs ih => exact congrArg (D.interpret (H.head i) ν) (funext ih)

variable {D} (h : L.Realizes D)

private theorem member_heq (i : H.Index) {a b : TyEnv H.params} (eq : a = b)
    (x : Val a (H.self ν i)) (y : Val b (H.self ν i)) (same : HEq x y) :
    HEq (member h ν a i x) (member h ν b i y) := by cases eq; cases eq_of_heq same; rfl

theorem child_expand (e : Shape H) (x : Val (arguments D ν δ σ) (e.type ν))
    (y : Val δ ((Shape.sub σ e).type ν)) (same : HEq x y) :
    child h ν δ σ e x = expand h ν δ (Shape.sub σ e) y := by
  induction e with
  | var k => exact congrArg (expand h ν δ (σ k)) (eq_of_heq same)
  | app i ts ih =>
    let a := arguments D ν (arguments D ν δ σ) ts
    let b := arguments D ν δ (fun k => Shape.sub σ (ts k))
    have eq : a = b := funext fun k => denote_sub σ D ν δ (ts k)
    exact eq_of_heq (joins σ ts (fun k => expand h ν δ (σ k))
      (fun k => expand h ν (arguments D ν δ σ) (ts k)) (fun k => expand h ν δ (Shape.sub σ (ts k)))
      (congrArg values eq) ih (member h ν a i x) (member h ν b i y) (member_heq ν h i eq x y same))

end Silmaril.Logic.Lem.Datatype.Nested.Mutual.Proofs
