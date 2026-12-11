module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Fold

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
open Core
variable {H : Header} {G : Group H} {L : Labels G} {D : TypeModel} {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (h : L.Realizes D) (P : (i : H.Index) → Val δ (H.self ν i) → Prop)

theorem inductionOn
    (step : ∀ i c xs, (∀ j, Code.All P (L.slot i c j) (xs j)) → P i (h.make ν δ i c xs))
    (i : H.Index) (x : Val δ (H.self ν i)) : P i x := by
  have go {s} {a : Code s} (t : Tree L (H.values D ν δ) a) :
      Code.All P a (h.fieldEquiv ν δ a t) := by
    induction t with
    | atom => trivial
    | pair _ _ l r => exact ⟨l, r⟩
    | many _ _ ih =>
      intro y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
      exact ih j
    | power _ _ ih => exact ih
    | node k c vs ih =>
      let xs := fun j => h.fieldEquiv ν δ (L.slot k c j) (vs j)
      have same : (fun j => (h.fieldEquiv ν δ (L.slot k c j)).symm (xs j)) = vs :=
        funext fun j => Equiv.symm_apply_apply _ _
      rw [← same]
      exact step k c xs ih
  let e := h.fieldEquiv ν δ (.member i)
  exact (congrArg (P i) (e.apply_symm_apply x)).mp (go (e.symm x))

variable {R : H.Index → Type} (b : L.Algebra (H.values D ν δ) R)

private theorem field {s} (a : Code s) (x : Tree L (H.values D ν δ) a) :
    x.fold b = Code.mapChildren (h.fold b) a (h.fieldEquiv ν δ a x) := by
  induction a with
  | atom => cases x; rfl
  | member i => exact congrArg (Tree.fold b) ((h.fieldEquiv ν δ (.member i)).symm_apply_apply x).symm
  | prod _ _ l r => cases x; exact congrArg₂ Prod.mk (l _) (r _)
  | power _ _ ih => cases x; exact funext fun _ => ih _
  | list a ih =>
    cases x with
    | many n xs =>
      change List.ofFn (fun j => (xs j).fold b) =
        List.map (Code.mapChildren (h.fold b) a) (List.map (h.fieldEquiv ν δ a) (List.ofFn xs))
      rw [List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext fun j => ih (xs j))

theorem fold_eq (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (L.args ν i c)) :
    h.fold b i (h.make ν δ i c xs) = b i c (fun j => Code.mapChildren (h.fold b) (L.slot i c j) (xs j)) := by
  let ys := fun j => (h.fieldEquiv ν δ (L.slot i c j)).symm (xs j)
  let e := h.fieldEquiv ν δ (.member i)
  change Tree.fold b (e.symm (e (.node i c ys))) = _
  rw [e.symm_apply_apply]
  refine congrArg (b i c) (funext fun j => ?_)
  exact (field h b _ (ys j)).trans (congrArg _ (Equiv.apply_symm_apply _ _))

private theorem map_eq {f g : (i : H.Index) → Val δ (H.self ν i) → R i}
    {s : Field H} (a : Code s) (x : Val δ (a.type ν))
    (same : Code.All (fun i v => f i v = g i v) a x) :
    Code.mapChildren f a x = Code.mapChildren g a x := by
  induction a with
  | atom => rfl
  | member => exact same
  | prod _ _ l r => exact congrArg₂ Prod.mk (l _ same.1) (r _ same.2)
  | list _ ih => exact List.map_congr_left fun v hv => ih v (same v hv)
  | power _ _ ih => exact funext fun j => ih _ (same j)

theorem fold_unique (f : (i : H.Index) → Val δ (H.self ν i) → R i)
    (eqn : ∀ i c xs, f i (h.make ν δ i c xs) = b i c (fun j => Code.mapChildren f (L.slot i c j) (xs j))) :
    f = h.fold b := by
  funext i x
  refine inductionOn h (fun k y => f k y = h.fold b k y) ?_ i x
  intro k c xs ih
  rw [eqn, fold_eq]
  exact congrArg (b k c) (funext fun j => map_eq _ _ (ih j))
end Silmaril.Logic.Lem.Datatype.Positive.Branching.Proofs
