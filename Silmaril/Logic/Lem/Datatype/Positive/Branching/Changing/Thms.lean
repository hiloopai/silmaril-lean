module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fold
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Fold

/-! # Simultaneous induction and the unique fold at every assignment -/

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {G : Group H} {U : Profiles} {L : Labels G (described U)} {D : TypeModel}
  (h : L.Realizes D)

theorem inductionOn (P : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → Prop)
    (step : ∀ i q c xs, (∀ j, All h P (unpack h i q c xs j)) → P i q (h.makeAt i q.1 q.2 c xs))
    (i : H.Index) (q : U.instanceAt H i) (x : SortOf U D i q) : P i q x :=
  Proofs.inductionOn h P step i q x

variable {R : (i : H.Index) → U.instanceAt H i → Type} (b : Algebra L D R)

theorem fold_eq (i : H.Index) (q : U.instanceAt H i) (c : G.Tag i) (xs : Curried.Args q.2 (L.argsAt i q.1 c)) :
    fold h b i q (h.makeAt i q.1 q.2 c xs) = b i q c (fun j => children h (fold h b) (unpack h i q c xs j)) :=
  Proofs.fold_eq h b i q c xs

theorem fold_unique (f : (i : H.Index) → (q : U.instanceAt H i) → SortOf U D i q → R i q)
    (eqn : ∀ i q c xs, f i q (h.makeAt i q.1 q.2 c xs) = b i q c (fun j => children h f (unpack h i q c xs j))) :
    f = fold h b :=
  Proofs.fold_unique h b f eqn

variable (L D) (ok : G.Checked)

/-- A later table may add carriers while retaining this group's interpretation. -/
theorem realizes_of {I J : TypeModel} (h : L.Realizes I) (old : Agrees H.old J I)
    (kept : ∀ i, J.interpret (U.head H i) = I.interpret (U.head H i)) : L.Realizes J := by
  intro i ν δ
  change (J.interpret (U.head H i) ν δ).carrier = Value L (contexts L J) (.member i) (ν, δ)
  rw [kept, contexts_eq L old]; exact h i ν δ

/-- Successive groups can share one table. The later declaration
must protect the earlier external and declared heads. -/
theorem joint (L : Labels G indexed) (D : TypeModel) (ok : G.Checked) {U : Header} {F : Group U} (K : Labels F indexed) (next : F.Checked)
    (old : H.old ⊆ U.old) (kept : ∀ i, H.head i ∈ U.old) :
    let J := install K (install L D ok) next
    L.Realizes J ∧ K.Realizes J :=
  let e := agrees K (install L D ok) next
  ⟨realizes_of L (realizes L D ok) (fun c hc => e c (old hc)) (fun i => e _ (kept i)),
    realizes K (install L D ok) next⟩

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
