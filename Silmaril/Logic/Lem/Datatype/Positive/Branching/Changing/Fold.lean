module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Model

/-! # Induction and folds with a different result type at each instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {G : Group H} {U : Profiles} {L : Labels G (described U)} {D : TypeModel}
  (h : L.Realizes D)

abbrev SortOf (U : Profiles) (D : TypeModel) (i : H.Index) (q : U.instanceAt H i) :=
  @Val _ D q.2 ((U.site H i).self q.1 i)

abbrev SortAt (D : TypeModel) (i : H.Index) (q : At H) := SortOf .common D i q

def All (P : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → Prop) :
    {s : Field H} → {a : Code s} → {u : ContextAt U s} → Tree L (contexts L D) a u → Prop
  | _, _, _, .atom .. => True
  | .member i, .member _, q, .node _ c xs => P i q (memberAt h i q (.node i c xs))
  | _, _, _, .pair x y => All P x ∧ All P y
  | _, _, _, .many _ xs => ∀ j, All P (xs j)
  | _, _, _, .power _ xs => ∀ j, All P (xs j)

def Result (R : (i : H.Index) → U.instanceAt H i → Type) : {s : Field H} → Code s → ContextAt U s → Type
  | _, .atom _, u => u.carrier
  | _, .member i, q => R i q
  | _, .prod x y, v => Result R x v.1 × Result R y v.2
  | _, .list x, v => List (Result R x v)
  | _, .power _ x, v => v.1.carrier → Result R x v.2

abbrev Algebra (L : Labels G (described U)) (D : TypeModel) (R : (i : H.Index) → U.instanceAt H i → Type) :=
  (i : H.Index) → (q : U.instanceAt H i) → (c : G.Tag i) →
    ((j : G.Slot i c) → Result R (L.slot i c j).1 (contexts L D i c j q)) → R i q

variable {R : (i : H.Index) → U.instanceAt H i → Type}

/-- Visit each immediate recursive child at its computed instance. -/
noncomputable def children (f : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → R i q) :
    {s : Field H} → {a : Code s} → {u : ContextAt U s} → Tree L (contexts L D) a u → Result R a u
  | _, _, _, .atom _ x => x
  | .member i, .member _, q, .node _ c xs => f i q (memberAt h i q (.node i c xs))
  | _, _, _, .pair x y => (children f x, children f y)
  | _, _, _, .many _ xs => List.ofFn fun j => children f (xs j)
  | _, _, _, .power _ xs => fun j => children f (xs j)

def Tree.fold (b : Algebra L D R) :
    {s : Field H} → {a : Code s} → {u : ContextAt U s} → Tree L (contexts L D) a u → Result R a u
  | _, _, _, .atom _ x => x
  | .member i, .member _, q, .node _ c xs => b i q c fun j => fold b (xs j)
  | _, _, _, .pair x y => (fold b x, fold b y)
  | _, _, _, .many _ xs => List.ofFn fun j => fold b (xs j)
  | _, _, _, .power _ xs => fun j => fold b (xs j)

noncomputable def fold (b : Algebra L D R) (i : H.Index) (q : U.instanceAt H i) (x : SortOf U D i q) : R i q :=
  ((memberAt h i q).symm x).fold b

noncomputable def unpack (i : H.Index) (q : U.instanceAt H i) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.argsAt i q.1 c)) (j : G.Slot i c) :=
  (field h q (L.slot i c j).1 (L.slot i c j).2).symm (xs j)

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
