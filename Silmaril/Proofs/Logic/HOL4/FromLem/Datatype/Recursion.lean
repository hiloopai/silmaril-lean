module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Recursion.Defs

public section

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Recursion
open Silmaril.Logic Silmaril.Logic.HOL4.FromLem.Datatype.Recursion
open Lem
open Lem.Datatype (Field Group Header Sizes)
variable {H : Header} {G : Group H} {I : Core.TypeModel} {R : H.Index → Type}
  (ν : Sizes H.lengths) (δ : Core.TyEnv H.params)
  (f : (i : H.Index) → Member (I := I) ν δ i → WithInput (I := I) ν δ R i)

private theorem original_map (s : Field H) (x : Core.Val δ (s.type ν))
    (ok : Field.All ν δ (fun i y => (f i y).1 = y) s x) :
    original ν δ s (Field.mapChildren ν δ f s x) = x := by
  induction s with
  | atom => rfl
  | member => exact ok
  | prod a b ha hb => exact congrArg₂ Prod.mk (ha x.1 ok.1) (hb x.2 ok.2)
  | list a ih =>
    change List.map _ (List.map _ (show List _ from x)) = (show List _ from x)
    rw [List.map_map]
    exact (List.map_congr_left (g := id) fun y mem => ih y (ok y mem)).trans (List.map_id _)

private theorem results_map (s : Field H) (x : Core.Val δ (s.type ν)) :
    results ν δ s (Field.mapChildren ν δ f s x) =
      Field.mapChildren ν δ (fun i y => (f i y).2) s x := by
  induction s with
  | atom | member => rfl
  | prod a b ha hb => exact congrArg₂ Prod.mk (ha x.1) (hb x.2)
  | list a ih =>
    change List.map _ (List.map _ (show List _ from x)) = List.map _ (show List _ from x)
    rw [List.map_map]
    exact List.map_congr_left fun y _ => ih y

private theorem all_intro (s : Field H) (x : Core.Val δ (s.type ν))
    (ok : ∀ i y, (f i y).1 = y) : Field.All ν δ (fun i y => (f i y).1 = y) s x := by
  induction s with
  | atom => trivial
  | member => exact ok _ x
  | prod a b ha hb => exact ⟨ha x.1, hb x.2⟩
  | list a ih => exact fun y _ => ih y

variable (h : G.Realizes I) (step : Step (I := I) ν δ G R)

private theorem apply_combined (i : H.Index) (c : G.Tag i) (xs : Core.Curried.Args δ (G.args ν i c))
    (ok : ∀ j, Field.All ν δ (fun i y => (f i y).1 = y) (G.field i c j) (xs j)) :
    combined ν δ h step i c (fun j => Field.mapChildren ν δ f (G.field i c j) (xs j)) =
      (h.make ν δ i c xs, step i c xs fun j =>
        Field.mapChildren ν δ (fun i y => (f i y).2) (G.field i c j) (xs j)) := by
  unfold combined
  have first := funext fun j => original_map ν δ f _ (xs j) (ok j)
  have second := funext fun j => results_map ν δ f (G.field i c j) (xs j)
  dsimp only
  rw [first, second]

private theorem preserves (i : H.Index) (x : Member (I := I) ν δ i) :
    (h.fold ν δ (combined ν δ h step) i x).1 = x := by
  refine h.inductionOn ν δ (fun i y => (h.fold ν δ (combined ν δ h step) i y).1 = y) ?_ i x
  intro j c xs ih
  rw [h.fold_make, apply_combined ν δ _ h step j c xs ih]

theorem recursor_make (i : H.Index) (c : G.Tag i) (xs : Core.Curried.Args δ (G.args ν i c)) :
    recursor ν δ h step i (h.make ν δ i c xs) =
      step i c xs (fun j => Field.mapChildren ν δ (recursor ν δ h step) (G.field i c j) (xs j)) := by
  unfold recursor
  rw [h.fold_make, apply_combined ν δ _ h step i c xs (fun j => all_intro ν δ _ _ (xs j) (preserves ν δ h step))]

theorem recursor_unique (g : (i : H.Index) → Member (I := I) ν δ i → R i)
    (eqn : ∀ i c xs, g i (h.make ν δ i c xs) =
      step i c xs (fun j => Field.mapChildren ν δ g (G.field i c j) (xs j))) :
    g = recursor ν δ h step := by
  let lift := fun i y => (y, g i y)
  have eq : lift = h.fold ν δ (combined ν δ h step) := by
    apply h.fold_unique
    intro i c xs
    rw [apply_combined ν δ lift h step i c xs (fun j => all_intro ν δ lift _ (xs j) (fun _ _ => rfl))]
    exact congrArg (Prod.mk _) (eqn i c xs)
  exact congrArg (fun fn i y => (fn i y).2) eq

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype.Recursion
