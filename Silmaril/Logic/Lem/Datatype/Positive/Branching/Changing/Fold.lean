module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Model

/-! # Induction and folds with a different result type at each instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {G : Group H} {L : Labels G indexed} {D : TypeModel}
  (h : L.Realizes D)

abbrev SortAt (D : TypeModel) (i : H.Index) (q : At H) := @Val _ D q.2 (H.self q.1 i)

def All (P : (i : H.Index) → (q : At H) → SortAt D i q → Prop) :
    {s : Field H} → {a : Code s} → {u : Context s} → Tree L (contexts L D) a u → Prop
  | _, _, _, .atom .. => True
  | _, _, _, .node (q := q) i c xs => P i q (member h q i (.node i c xs))
  | _, _, _, .pair x y => All P x ∧ All P y
  | _, _, _, .many _ xs => ∀ j, All P (xs j)
  | _, _, _, .power _ xs => ∀ j, All P (xs j)

def Result (R : H.Index → At H → Type) : {s : Field H} → Code s → Context s → Type
  | _, .atom _, u => u.carrier
  | _, .member i, q => R i q
  | _, .prod x y, v => Result R x v.1 × Result R y v.2
  | _, .list x, v => List (Result R x v)
  | _, .power _ x, v => v.1.carrier → Result R x v.2

abbrev Algebra (L : Labels G indexed) (D : TypeModel) (R : H.Index → At H → Type) :=
  (i : H.Index) → (q : At H) → (c : G.Tag i) →
    ((j : G.Slot i c) → Result R (L.slot i c j).1 (contexts L D i c j q)) → R i q

variable {R : H.Index → At H → Type}

/-- Visit each immediate recursive child at its computed instance. -/
noncomputable def children (f : (i : H.Index) → (q : At H) → SortAt D i q → R i q) :
    {s : Field H} → {a : Code s} → {u : Context s} → Tree L (contexts L D) a u → Result R a u
  | _, _, _, .atom _ x => x
  | _, _, _, .node (q := q) i c xs => f i q (member h q i (.node i c xs))
  | _, _, _, .pair x y => (children f x, children f y)
  | _, _, _, .many _ xs => List.ofFn fun j => children f (xs j)
  | _, _, _, .power _ xs => fun j => children f (xs j)

def Tree.fold (b : Algebra L D R) :
    {s : Field H} → {a : Code s} → {u : Context s} → Tree L (contexts L D) a u → Result R a u
  | _, _, _, .atom _ x => x
  | _, _, _, .node (q := q) i c xs => b i q c fun j => fold b (xs j)
  | _, _, _, .pair x y => (fold b x, fold b y)
  | _, _, _, .many _ xs => List.ofFn fun j => fold b (xs j)
  | _, _, _, .power _ xs => fun j => fold b (xs j)

noncomputable def fold (b : Algebra L D R) (i : H.Index) (q : At H) (x : SortAt D i q) : R i q :=
  ((member h q i).symm x).fold b

noncomputable def unpack (i : H.Index) (q : At H) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args q.1 i c)) (j : G.Slot i c) :=
  (field h q (L.slot i c j).1 (L.slot i c j).2).symm (xs j)

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
