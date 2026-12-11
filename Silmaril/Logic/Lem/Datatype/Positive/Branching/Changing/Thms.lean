module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fold
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Fold

/-! # Simultaneous induction and the unique fold at every assignment -/

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {G : Group H} {L : Labels G indexed} {D : TypeModel}
  (h : L.Realizes D)

theorem inductionOn (P : (i : H.Index) → (q : At H) → SortAt D i q → Prop)
    (step : ∀ i q c xs, (∀ j, All h P (unpack h i q c xs j)) → P i q (h.make q.1 q.2 i c xs))
    (i : H.Index) (q : At H) (x : SortAt D i q) : P i q x :=
  Proofs.inductionOn h P step i q x

variable {R : H.Index → At H → Type} (b : Algebra L D R)

theorem fold_eq (i : H.Index) (q : At H) (c : G.Tag i) (xs : Curried.Args q.2 (L.args q.1 i c)) :
    fold h b i q (h.make q.1 q.2 i c xs) = b i q c (fun j => children h (fold h b) (unpack h i q c xs j)) :=
  Proofs.fold_eq h b i q c xs

theorem fold_unique (f : (i : H.Index) → (q : At H) → SortAt D i q → R i q)
    (eqn : ∀ i q c xs, f i q (h.make q.1 q.2 i c xs) = b i q c (fun j => children h f (unpack h i q c xs j))) :
    f = fold h b :=
  Proofs.fold_unique h b f eqn

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
