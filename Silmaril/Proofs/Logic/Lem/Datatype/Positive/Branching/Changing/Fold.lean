module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fold

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Proofs
open Core
variable {H : Header} {G : Group H} {U : Profiles} {L : Labels G (described U)} {D : TypeModel}
  (h : L.Realizes D)

theorem inductionOn (P : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → Prop)
    (step : ∀ i q c xs, (∀ j, All h P (unpack h i q c xs j)) → P i q (h.makeAt i q.1 q.2 c xs))
    (i : H.Index) (q : U.instanceAt H i) (x : SortOf U D i q) : P i q x := by
  have go {s : Field H} {a : Code s} {u : ContextAt U s} (t : Tree L (contexts L D) a u) : All h P t := by
    induction t with
    | atom => trivial
    | pair _ _ l r => exact ⟨l, r⟩
    | many _ _ ih | power _ _ ih => exact ih
    | @node k v c ts ih =>
      let xs := fun j => field h v (L.slot k c j).1 (L.slot k c j).2 (ts j)
      have same : unpack h k v c xs = ts := funext fun _ => Equiv.symm_apply_apply _ _
      rw [← same]
      exact step k v c xs (same ▸ ih)
  obtain ⟨t, rfl⟩ := (memberAt h i q).surjective x
  cases t with | node _ c xs => exact go (.node i c xs)

variable {R : (i : H.Index) → U.instanceAt H i → Type} (b : Algebra L D R)

private theorem gather {s : Field H} {a : Code s} {u : ContextAt U s} (t : Tree L (contexts L D) a u) :
    children h (fold h b) t = t.fold b := by
  induction t with
  | atom => rfl
  | node => exact congrArg (Tree.fold b) (Equiv.symm_apply_apply _ _)
  | pair _ _ l r => exact congrArg₂ Prod.mk l r
  | many _ _ ih => exact congrArg List.ofFn (funext ih)
  | power _ _ ih => exact funext ih

theorem fold_eq (i : H.Index) (q : U.instanceAt H i) (c : G.Tag i) (xs : Curried.Args q.2 (L.argsAt i q.1 c)) :
    fold h b i q (h.makeAt i q.1 q.2 c xs) = b i q c (fun j => children h (fold h b) (unpack h i q c xs j)) := by
  refine (congrArg (Tree.fold b) (tree_makeAt h i q c xs)).trans ?_
  exact congrArg (b i q c) (funext fun j => (gather h b (unpack h i q c xs j)).symm)

private theorem agree {f g : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → R i q}
    {s : Field H} {a : Code s} {u : ContextAt U s} (t : Tree L (contexts L D) a u)
    (eq : All h (fun i q x => f i q x = g i q x) t) : children h f t = children h g t := by
  induction t with
  | atom => rfl
  | node => exact eq
  | pair _ _ l r => exact congrArg₂ Prod.mk (l eq.1) (r eq.2)
  | many _ _ ih => exact congrArg List.ofFn (funext fun j => ih j (eq j))
  | power _ _ ih => exact funext fun j => ih j (eq j)

theorem fold_unique (f : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → R i q)
    (eqn : ∀ i q c xs, f i q (h.makeAt i q.1 q.2 c xs) = b i q c (fun j => children h f (unpack h i q c xs j))) :
    f = fold h b := by
  funext i q x
  refine inductionOn h (fun k v y => f k v y = fold h b k v y) ?_ i q x
  intro k v c xs ih
  rw [eqn, fold_eq]
  exact congrArg (b k v c) (funext fun j => agree h _ (ih j))

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Proofs
