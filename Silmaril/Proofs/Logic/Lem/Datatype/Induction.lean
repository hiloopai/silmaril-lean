module

public import Silmaril.Logic.Lem.Datatype.Induction.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs
open Core

variable {H : Header} {G : Group H} {I : TypeModel} (h : G.Realizes I)
  (ν : Sizes H.lengths) (δ : TyEnv H.params)
  (P : (i : H.Index) → Val δ (H.self ν i) → Prop)

private theorem field_node (i : H.Index) (c : G.Tag i)
    (xs : (j : G.Slot i c) → G.Tree (H.values I ν δ) (G.field i c j)) :
    h.fieldEquiv ν δ (.member i) (.node i c xs) =
      h.make ν δ i c (fun j => h.fieldEquiv ν δ _ (xs j)) :=
  congrArg (fun zs => h.fieldEquiv ν δ (.member i) (.node i c zs))
    (funext fun j => ((h.fieldEquiv ν δ _).symm_apply_apply (xs j)).symm)

theorem inductionOn
    (step : ∀ i c xs, (∀ j, Field.All ν δ P (G.field i c j) (xs j)) →
      P i (h.make ν δ i c xs)) (i : H.Index) (x : Val δ (H.self ν i)) : P i x := by
  have all {s : Field H} (t : G.Tree (H.values I ν δ) s) :
      Field.All ν δ P s (h.fieldEquiv ν δ s t) := by
    induction t with
    | atom => trivial
    | node i c xs ih => rw [field_node]; exact step i c _ ih
    | pair _ _ hx hy => exact ⟨hx, hy⟩
    | many n xs ih =>
      intro x hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
      exact ih j
  let e := h.fieldEquiv ν δ (.member i)
  exact (e.apply_symm_apply x) ▸ all (e.symm x)

variable {R : H.Index → Type} (b : G.Algebra (H.values I ν δ) R)

private theorem fold_field {s : Field H} (t : G.Tree (H.values I ν δ) s) :
    t.fold b = Field.mapChildren ν δ (h.fold ν δ b) s (h.fieldEquiv ν δ s t) := by
  induction t with
  | atom => rfl
  | node i c xs _ =>
    exact congrArg (Tree.fold b) ((h.fieldEquiv ν δ (.member i)).symm_apply_apply _).symm
  | pair _ _ hx hy => exact congrArg₂ Prod.mk hx hy
  | many n xs ih =>
    change List.ofFn _ = List.map _ (List.map _ (List.ofFn xs))
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext ih)

theorem fold_make (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (G.args ν i c)) :
    h.fold ν δ b i (h.make ν δ i c xs) =
      b i c (fun j => Field.mapChildren ν δ (h.fold ν δ b) (G.field i c j) (xs j)) := by
  let ts := fun j => (h.fieldEquiv ν δ (G.field i c j)).symm (xs j)
  change Tree.fold b ((h.fieldEquiv ν δ (.member i)).symm
    (h.fieldEquiv ν δ (.member i) (.node i c ts))) = _
  rw [Equiv.symm_apply_apply, Tree.fold]
  refine congrArg (b i c) (funext fun j => ?_)
  rw [fold_field h, show h.fieldEquiv ν δ _ (ts j) = xs j from Equiv.apply_symm_apply ..]

private theorem congr_map {f g : (i : H.Index) → Val δ (H.self ν i) → R i}
    (s : Field H) (x : Val δ (s.type ν))
    (same : Field.All ν δ (fun i v => f i v = g i v) s x) :
    Field.mapChildren ν δ f s x = Field.mapChildren ν δ g s x := by
  induction s with
  | atom => rfl
  | member => exact same
  | prod _ _ ha hb => exact congrArg₂ Prod.mk (ha _ same.1) (hb _ same.2)
  | list _ ih => exact List.map_congr_left (fun v hv => ih v (same v hv))

theorem fold_unique (f : (i : H.Index) → Val δ (H.self ν i) → R i)
    (eqn : ∀ i c xs, f i (h.make ν δ i c xs) =
      b i c (fun j => Field.mapChildren ν δ f (G.field i c j) (xs j))) :
    f = h.fold ν δ b := by
  funext i x
  refine inductionOn h ν δ (fun i x => f i x = h.fold ν δ b i x) ?_ i x
  intro k c xs ih
  rw [eqn, fold_make]
  exact congrArg (b k c) (funext fun j => congr_map ν δ _ _ (ih j))

end Silmaril.Logic.Lem.Datatype.Group.Proofs
