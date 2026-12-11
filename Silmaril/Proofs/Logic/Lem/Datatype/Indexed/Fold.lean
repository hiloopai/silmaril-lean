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
  | .member i, q, x => P i q (cast (h.carrier i q.1 q.2).symm x)
  | .prod a b, q, x =>
    let p := L.pairEquiv D q.1 q.2 x
    lift a q.1 p.1 ∧ lift b q.2 p.2
  | .list a, q, x => ∀ j, lift a q ((L.manyEquiv D (a := a) q x).2 j)
  | .power d a, q, x => ∀ j, lift a q ((L.powerEquiv D d (a := a) q x) j)
  | .wrap w a, q, x => ∀ j, lift a q ((L.wrapEquiv D w (a := a) q x).2 j)

private theorem all_field {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s) (ready : a.Ready D)
    (x : L.Value D a.form (a.context D q)) (ok : lift h P _ _ x) :
    Label.All q P a ready (h.fieldEquiv q a ready x) := by
  induction a with
  | atom => trivial
  | child => exact ok
  | prod _ _ l r => exact ⟨l ready.1 _ ok.1, r ready.2 _ ok.2⟩
  | list _ ih =>
    intro y hy
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hv
    exact ih ready _ (ok j)
  | power d a ih =>
    intro v
    exact ih ready _ (ok ((d.equiv D q.1 q.2).symm v))
  | wrap w safe ws a ih =>
    let e := Label.unpack q w ws a ready.1
    let ys := L.wrapEquiv D w _ x
    let us := ys.map (h.fieldEquiv q a ready.2)
    change ∀ j, Label.All q P a ready.2 ((e (e.symm us)).2 j)
    rw [e.apply_symm_apply]
    exact fun j => ih ready.2 (ys.2 j) (ok j)

theorem inductionOn
    (step : ∀ i q c xs, (∀ j, Label.All q P (L.slot i c j) (h.ready i c j) (xs j)) → P i q (h.make i q c xs))
    (i : H.Index) (q : Instance (heads i)) (x : Carrier D (heads i) q) : P i q x := by
  have alg : L.Algebra D (lift h P) := {
    atom _ _ _ := trivial
    pair _ _ l r := ⟨l, r⟩
    many _ _ _ ih := ih
    power _ _ _ _ ih := ih
    wrapped _ _ _ _ _ ih := ih
    node k r c vs ih := by
      let xs := fun j => h.fieldEquiv r (L.slot k c j) (h.ready k c j) (vs j)
      have same : (fun j => (h.fieldEquiv r (L.slot k c j) (h.ready k c j)).symm (xs j)) = vs :=
        funext fun j => Equiv.symm_apply_apply _ _
      have hk := step k r c xs (fun j => all_field h P r _ (h.ready k c j) _ (ih j))
      exact (congrArg (fun us => lift h P (.member k) r ((L.nodeEquiv D k r).symm ⟨c, us⟩)) same).mp hk }
  let e := Equiv.cast (h.carrier i q.1 q.2)
  exact (congrArg (P i q) (e.symm_apply_apply x)).mp (alg.fold (e x))

variable {R : Results heads} (b : L.Branches D R)

private theorem fold_field {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s) (ready : a.Ready D)
    (x : L.Value D a.form (a.context D q)) :
    b.algebra.fold x = Label.mapChildren q (h.fold b) a ready (h.fieldEquiv q a ready x) := by
  induction a with
  | atom => obtain ⟨t, y⟩ := x; cases t; rfl
  | child i ws ts =>
    let r := (Label.child i ws ts).context D q
    exact congrArg (fun v => b.algebra.fold v) ((Equiv.cast (h.carrier i r.1 r.2)).apply_symm_apply x).symm
  | prod a a' l r =>
    obtain ⟨t, v⟩ := x
    cases t with
    | pair y z => exact congrArg₂ Prod.mk (l ready.1 ⟨y, v.1⟩) (r ready.2 ⟨z, v.2⟩)
  | list a ih =>
    obtain ⟨t, v⟩ := x
    cases t with
    | many n xs =>
      let ys (j : Fin n) : L.Value D _ (a.context D q) := ⟨xs j, v j⟩
      change List.ofFn (fun j => b.algebra.fold (ys j)) =
        List.map (Label.mapChildren q (h.fold b) a ready) (List.map (h.fieldEquiv q a ready) (List.ofFn ys))
      rw [List.map_ofFn, List.map_ofFn]
      exact congrArg List.ofFn (funext fun j => ih ready (ys j))
  | power d a ih =>
    obtain ⟨t, v⟩ := x
    cases t with
    | power _ xs =>
      funext j
      exact (ih ready ⟨xs j, v j⟩).trans (congrArg (Label.mapChildren q (h.fold b) a ready)
        (h.apply_field d a q ready ⟨.power d xs, v⟩ j).symm)
  | wrap w safe ws a ih =>
    obtain ⟨t, v⟩ := x
    cases t with
    | wrapped _ z xs =>
      let ys (j : (w.paths z).Index) : L.Value D a.form (a.context D q) := ⟨xs j, v j⟩
      let e := Label.unpack q w ws a ready.1
      let us : w.Applied _ := ⟨z, fun j => h.fieldEquiv q a ready.2 (ys j)⟩
      change (⟨z, fun j => b.algebra.fold (ys j)⟩ : w.Applied _) =
        (e (e.symm us)).map (Label.mapChildren q (h.fold b) a ready.2)
      rw [e.apply_symm_apply]
      exact congrArg (Sigma.mk z) (funext fun j => ih ready.2 (ys j))

theorem fold_eq (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args i q.1 c)) :
    h.fold b i q (h.make i q c xs) =
      b i q c (fun j => Label.mapChildren q (h.fold b) (L.slot i c j) (h.ready i c j) (xs j)) := by
  let ys := fun j => (h.fieldEquiv q (L.slot i c j) (h.ready i c j)).symm (xs j)
  have eq : h.fold b i q (h.make i q c xs) = b i q c (fun j => b.algebra.fold (ys j)) :=
    eq_of_heq (h.fold_make b.algebra i q c xs)
  rw [eq]
  refine congrArg (b i q c) (funext fun j => ?_)
  rw [fold_field h b q (L.slot i c j) (h.ready i c j), show h.fieldEquiv q _ (h.ready i c j) (ys j) = xs j from Equiv.apply_symm_apply ..]

private theorem congr_map
    {f g : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → R i q}
    {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s) (ready : a.Ready D)
    (x : Val q.2 (a.template.erase q.1)) (same : Label.All q (fun i r v => f i r v = g i r v) a ready x) :
    Label.mapChildren q f a ready x = Label.mapChildren q g a ready x := by
  induction a with
  | atom => rfl
  | child => exact same
  | prod _ _ l r => exact congrArg₂ Prod.mk (l ready.1 _ same.1) (r ready.2 _ same.2)
  | list _ ih => exact List.map_congr_left (fun v hv => ih ready v (same v hv))
  | power d _ ih => exact funext fun j => ih ready _ (same (d.equiv D q.1 q.2 j))
  | wrap _ _ _ _ ih => exact congrArg (Sigma.mk _) (funext fun j => ih ready.2 _ (same j))

theorem fold_unique
    (f : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → R i q)
    (eqn : ∀ i q c xs, f i q (h.make i q c xs) =
      b i q c (fun j => Label.mapChildren q f (L.slot i c j) (h.ready i c j) (xs j))) :
    f = h.fold b := by
  funext i q x
  refine inductionOn h (fun i q x => f i q x = h.fold b i q x) ?_ i q x
  intro k r c xs ih
  rw [eqn, fold_eq]
  exact congrArg (b k r c) (funext fun j => congr_map r _ _ _ (ih j))

private theorem le_sum {xs : List Nat} {n : Nat} (mem : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left ..)

private theorem all_lt {p : TypeCtor} (q : Instance p) {s : Field H}
    (a : Label heads p s) (ready : a.Ready D) (x : Val q.2 (a.template.erase q.1)) {n : Nat}
    (lt : Results.total a.form (a.context D q) (Label.mapChildren q h.nodeCount a ready x) < n) :
    Label.All q (fun i r y => h.nodeCount i r y < n) a ready x := by
  induction a with
  | atom => trivial
  | child => exact lt
  | prod a b l r =>
    exact ⟨l ready.1 _ (lt_of_le_of_lt (Nat.le_add_right ..) lt), r ready.2 _ (lt_of_le_of_lt (Nat.le_add_left ..) lt)⟩
  | list a ih =>
    intro y hy
    apply ih ready
    exact lt_of_le_of_lt (le_sum (List.mem_map_of_mem (List.mem_map_of_mem hy))) lt
  | power d a ih =>
    intro v
    obtain ⟨j, rfl⟩ := (d.equiv D q.1 q.2).surjective v
    apply ih ready
    let f := fun k => Results.total a.form (a.context D q)
      (Label.mapChildren q h.nodeCount a ready (x (d.equiv D q.1 q.2 k)))
    exact lt_of_le_of_lt (le_sum (List.mem_map_of_mem (f := f) (d.mem_enum j))) lt
  | wrap w _ ws a ih =>
    intro j
    apply ih ready.2
    let t := Label.unpack q w ws a ready.1 x
    let f := fun k => Results.total a.form (a.context D q) (Label.mapChildren q h.nodeCount a ready.2 (t.2 k))
    exact lt_of_le_of_lt (le_sum (List.mem_map_of_mem (f := f) ((w.paths t.1).mem_enum j))) lt

theorem child_lt (i : H.Index) (q : Instance (heads i)) (c : G.Tag i)
    (xs : Curried.Args q.2 (L.args i q.1 c)) (j : G.Slot i c) :
    Label.All q (fun k r y => h.nodeCount k r y < h.nodeCount i q (h.make i q c xs))
      (L.slot i c j) (h.ready i c j) (xs j) := by
  apply all_lt
  unfold Realizes.nodeCount
  rw [fold_eq]
  exact Nat.lt_succ_of_le (le_sum (List.mem_ofFn.mpr ⟨j, rfl⟩))

end Silmaril.Logic.Lem.Datatype.Indexed.Labels.Proofs
