module

public import Silmaril.Logic.Lem.Datatype.Indexed.Fold.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Labels.Proofs
open Core

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {L : Labels G heads} {D : TypeModel} (h : L.Realizes D)
  (P : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → Prop)

private def lift : L.Motive D
  | .atom _, _, _ => True
  | .member i, q, x => P i q (cast (h i q.1 q.2).symm x)
  | .prod a b, q, x =>
    let p := L.pairEquiv D q.1 q.2 x
    lift a q.1 p.1 ∧ lift b q.2 p.2
  | .list a, q, x => ∀ j, lift a q ((L.manyEquiv D (a := a) q x).2 j)

private theorem all_field {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s)
    (x : L.Value D s (a.context D q)) (ok : lift h P _ _ x) :
    Label.All q P a (h.fieldEquiv q a x) := by
  induction a with
  | atom => trivial
  | child => exact ok
  | prod _ _ l r => exact ⟨l _ ok.1, r _ ok.2⟩
  | list _ ih =>
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact ih _ (ok j)

theorem inductionOn
    (step : ∀ i q c xs, (∀ j, Label.All q P (L.slot i c j) (xs j)) → P i q (h.make i q c xs))
    (i : H.Index) (q : Instance (heads i)) (x : Carrier D (heads i) q) : P i q x := by
  have alg : L.Algebra D (lift h P) := {
    atom _ _ _ := trivial
    pair _ _ l r := ⟨l, r⟩
    many _ _ _ ih := ih
    node k r c vs ih := by
      let xs := fun j => h.fieldEquiv r (L.slot k c j) (vs j)
      have same : (fun j => (h.fieldEquiv r (L.slot k c j)).symm (xs j)) = vs :=
        funext fun j => Equiv.symm_apply_apply _ _
      have hk := step k r c xs (fun j => all_field h P r _ _ (ih j))
      exact (congrArg (fun us => lift h P (.member k) r ((L.nodeEquiv D k r).symm ⟨c, us⟩)) same).mp hk }
  let e := Equiv.cast (h i q.1 q.2)
  exact (congrArg (P i q) (e.symm_apply_apply x)).mp (alg.fold (e x))

variable {R : Results heads} (b : L.Branches D R)

private theorem fold_field {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s)
    (x : L.Value D s (a.context D q)) :
    b.algebra.fold x = Label.mapChildren q (h.fold b) a (h.fieldEquiv q a x) := by
  induction a with
  | atom => obtain ⟨t, y⟩ := x; cases t; rfl
  | child i ws ts =>
    let r := (Label.child i ws ts).context D q
    exact congrArg (fun v => b.algebra.fold v) ((Equiv.cast (h i r.1 r.2)).apply_symm_apply x).symm
  | prod a a' l r =>
    obtain ⟨t, v⟩ := x
    cases t with
    | pair y z => exact congrArg₂ Prod.mk (l ⟨y, v.1⟩) (r ⟨z, v.2⟩)
  | list a ih =>
    obtain ⟨t, v⟩ := x
    cases t with
    | many n xs =>
      let ys (j : Fin n) : L.Value D _ (a.context D q) := ⟨xs j, v j⟩
      change List.ofFn (fun j => b.algebra.fold (ys j)) =
        List.map (Label.mapChildren q (h.fold b) a) (List.map (h.fieldEquiv q a) (List.ofFn ys))
      rw [List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext fun j => ih (ys j))

theorem fold_eq (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args i q.1 c)) :
    h.fold b i q (h.make i q c xs) =
      b i q c (fun j => Label.mapChildren q (h.fold b) (L.slot i c j) (xs j)) := by
  let ys := fun j => (h.fieldEquiv q (L.slot i c j)).symm (xs j)
  have eq : h.fold b i q (h.make i q c xs) = b i q c (fun j => b.algebra.fold (ys j)) :=
    eq_of_heq (h.fold_make b.algebra i q c xs)
  rw [eq]
  refine congrArg (b i q c) (funext fun j => ?_)
  rw [fold_field h, show h.fieldEquiv q _ (ys j) = xs j from Equiv.apply_symm_apply ..]

private theorem congr_map
    {f g : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → R i q}
    {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s)
    (x : Val q.2 (a.template.erase q.1)) (same : Label.All q (fun i r v => f i r v = g i r v) a x) :
    Label.mapChildren q f a x = Label.mapChildren q g a x := by
  induction a with
  | atom => rfl
  | child => exact same
  | prod _ _ l r => exact congrArg₂ Prod.mk (l _ same.1) (r _ same.2)
  | list _ ih => exact List.map_congr_left (fun v hv => ih v (same v hv))

theorem fold_unique
    (f : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → R i q)
    (eqn : ∀ i q c xs, f i q (h.make i q c xs) =
      b i q c (fun j => Label.mapChildren q f (L.slot i c j) (xs j))) :
    f = h.fold b := by
  funext i q x
  refine inductionOn h (fun i q x => f i q x = h.fold b i q x) ?_ i q x
  intro k r c xs ih
  rw [eqn, fold_eq]
  exact congrArg (b k r c) (funext fun j => congr_map r _ _ (ih j))

private theorem le_sum {xs : List Nat} {n : Nat} (mem : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem all_lt {p : TypeCtor} (q : Instance p) {s : Field H}
    (a : Label heads p s) (x : Val q.2 (a.template.erase q.1)) {n : Nat}
    (lt : Results.total s (a.context D q) (Label.mapChildren q h.nodeCount a x) < n) :
    Label.All q (fun i r y => h.nodeCount i r y < n) a x := by
  induction a with
  | atom => trivial
  | child => exact lt
  | prod a b l r =>
    exact ⟨l _ (lt_of_le_of_lt (Nat.le_add_right ..) lt), r _ (lt_of_le_of_lt (Nat.le_add_left ..) lt)⟩
  | list a ih =>
    intro y hy
    apply ih
    exact lt_of_le_of_lt (le_sum (List.mem_map_of_mem (List.mem_map_of_mem hy))) lt

theorem child_lt (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args i q.1 c)) (j : G.Slot i c) :
    Label.All q (fun k r y => h.nodeCount k r y < h.nodeCount i q (h.make i q c xs))
      (L.slot i c j) (xs j) := by
  apply all_lt
  unfold Realizes.nodeCount
  rw [fold_eq]
  exact Nat.lt_succ_of_le (le_sum (List.mem_ofFn.mpr ⟨j, rfl⟩))

end Silmaril.Logic.Lem.Datatype.Indexed.Labels.Proofs
