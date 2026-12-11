module

public import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Defs
public import Silmaril.Logic.Lem.Datatype.Indexed.Operators
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Fold

/-! # Induction and unique structural folds on parameter-changing datatypes -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels.Realizes
open Core

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {L : Labels G heads} {D : TypeModel} (h : L.Realizes D)

/-- Induct simultaneously on every instance. Each constructor receives a
hypothesis at every recursive leaf of its typed fields. -/
theorem inductionOn
    (P : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → Prop)
    (step : ∀ i q c xs, (∀ j, Label.All q P (L.slot i c j) (h.ready i c j) (xs j)) → P i q (h.make i q c xs))
    (i : H.Index) (q : Instance (heads i)) (x : Carrier D (heads i) q) : P i q x :=
  Proofs.inductionOn h P step i q x

variable {R : Results heads} (b : L.Branches D R)

/-- The recursion equation on the original Core arguments, including
external fields and children inside products and lists. -/
theorem fold_eq (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args i q.1 c)) :
    h.fold b i q (h.make i q c xs) =
      b i q c (fun j => Label.mapChildren q (h.fold b) (L.slot i c j) (h.ready i c j) (xs j)) :=
  Proofs.fold_eq h b i q c xs

/-- The constructor equations determine the function on all carriers,
including instances reached at different widths or type arguments. -/
theorem fold_unique
    (f : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → R i q)
    (eqn : ∀ i q c xs, f i q (h.make i q c xs) =
      b i q c (fun j => Label.mapChildren q f (L.slot i c j) (h.ready i c j) (xs j))) :
    f = h.fold b :=
  Proofs.fold_unique h b f eqn

variable (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
  (xs : Curried.Args q.2 (L.args i q.1 c))

theorem nodeCount_make :
    h.nodeCount i q (h.make i q c xs) =
      L.countNodes D i q c (fun j => Label.mapChildren q h.nodeCount (L.slot i c j) (h.ready i c j) (xs j)) :=
  h.fold_eq (L.countNodes D) i q c xs

/-- Every recursive position of a constructor, including inside a list
or product, has a strictly smaller constructor count. -/
theorem child_lt (j : G.Slot i c) :
    Label.All q (fun k r y => h.nodeCount k r y < h.nodeCount i q (h.make i q c xs))
      (L.slot i c j) (h.ready i c j) (xs j) :=
  Proofs.child_lt h i q c xs j

/-- A successful tag test gives the same bound on the actual selected
fields. There is no such requirement on the default for a missed tag. -/
theorem select_lt (x : Carrier D (heads i) q) (hit : h.test i q c x = true) (j : G.Slot i c) :
    Label.All q (fun k r y => h.nodeCount k r y < h.nodeCount i q x)
      (L.slot i c j) (h.ready i c j) (h.select i q c x j) := by
  have smaller := h.child_lt i q c (h.select i q c x) j
  rwa [h.make_select i q c x hit] at smaller

end Silmaril.Logic.Lem.Datatype.Indexed.Labels.Realizes
