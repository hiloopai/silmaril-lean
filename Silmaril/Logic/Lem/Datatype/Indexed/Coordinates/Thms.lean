module

public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Coordinates.Fields
import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Coordinates.Fold

/-! # Constructor, elimination and representation laws for indexed groups -/

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Coordinates

open Core
universe u
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {L : Labels G heads}
  {D : TypeModel} (h : L.Realizes D) {R : Results heads} (b : L.Branches D R) (e : Maps L D R)

theorem field_apply {p} (q : Instance p) {s : Field H} (a : Label heads p s) (r : a.Ready D)
    (x : Val q.2 (a.template.erase q.1)) :
    field e q a r x = Label.mapChildren q (fun i t => e i t) a r x :=
  Proofs.field_apply q e a r x

/-- The constructor algebra determines every coordinate, even at
assignments reached only through earlier wrappers. -/
theorem preserves_iff : Preserves h b e ↔ (fun i q x => e i q x) = h.fold b :=
  Proofs.preserves_iff h b e

/-- An independent family can represent the datatype with these
constructors exactly when evaluating finite shapes in it is bijective.
The right-hand side uses only the labels, external types and target algebra. -/
theorem representable_iff :
    (∃ m, Preserves h b m) ↔ ∀ i q, Function.Bijective (fold b i q) :=
  Proofs.representable_iff h b

/-- Disjoint, injective branches suffice even if some target values have no tag. -/
theorem fold_injective_of
    (mono : ∀ i q, Function.Injective (fun t : Σ c, Args L D R i q c => b i q t.1 t.2)) :
    ∀ i q, Function.Injective (h.fold b i q) :=
  Proofs.fold_injective_of h b mono

include h in
/-- Disjoint, injective constructors make the fold faithful. The proof
reflects equality recursively through products, lists and wrapper positions. -/
theorem fold_injective (v : View L D R) (i : H.Index) (q : Instance (heads i)) :
    Function.Injective (fold (ctor v) i q) :=
  Proofs.fold_injective h v i q

/-- For a view, only generation by finite shapes remains to be shown. -/
theorem view_iff (v : View L D R) :
    (∃ m, Preserves h (ctor v) m) ↔ ∀ i q, Function.Surjective (fold (ctor v) i q) := by
  rw [representable_iff]
  exact ⟨fun ok i q => (ok i q).2, fun ok i q => ⟨fold_injective h v i q, ok i q⟩⟩

theorem canonical : Preserves h (ctor (out L D)) (carrier h) :=
  Proofs.canonical h

variable (i : H.Index) (q : Instance (heads i)) (c : G.Tag i) {Y : Type u}

theorem fold_eq (x : Carrier D (heads i) q) :
    fold b i q (carrier h i q x) = h.fold b i q x := rfl

theorem callable_apply {r} (y : Val q.2 r ≃ Y) (f : Val q.2 (Ty.arrows (L.args i q.1 c) r))
    (xs : Curried.Args q.2 (L.args i q.1 c)) :
    callable L e i q c y f (args L e i q c xs) = y (Curried.uncurry q.2 _ r f xs) :=
  congrArg (fun zs => y (Curried.uncurry q.2 _ r f zs)) ((args L e i q c).symm_apply_apply xs)

variable {h e} {v : View L D R} (ok : Preserves h (ctor v) e)

@[simp] theorem cases_ctor (a : ∀ t, Args L D R i q t → Y) (xs : Args L D R i q c) :
    cases v i q a (ctor v i q c xs) = a c xs := by
  unfold cases ctor; rw [Equiv.apply_symm_apply]

include ok in
theorem split (x : Carrier D (heads i) q) :
    v i q (e i q x) = Equiv.sigmaCongrRight (args L e i q) (h.out i q x) := by
  obtain ⟨t, xs, rfl⟩ := h.exhaustive i q x
  rw [ok, Labels.Realizes.out_make]; exact (v i q).apply_symm_apply _

include ok in
theorem cases_hit (a : ∀ t, Args L D R i q t → Y) (x : Carrier D (heads i) q)
    (hit : h.test i q c x = true) :
    cases v i q a (e i q x) = a c (args L e i q c (h.select i q c x)) := by
  conv_lhs => rw [← h.make_select i q c x hit, ok, cases_ctor]

include ok in
theorem cases_curried {r} (y : Val q.2 r ≃ Y)
    (a : ∀ t, Val q.2 (Ty.arrows (L.args i q.1 t) r)) (x : Carrier D (heads i) q) :
    cases v i q (fun t => callable L e i q t y (a t)) (e i q x) =
      let z := h.out i q x
      y (Curried.uncurry q.2 _ r (a z.1) z.2) := by
  unfold cases; rw [split i q ok]; exact callable_apply e i q _ y _ _

include ok in
theorem decomposition_eq : decomposition v e i q = h.out i q := by
  apply Equiv.ext; intro x
  change (Equiv.sigmaCongrRight _).symm (v i q (e i q x)) = _
  rw [split i q ok, Equiv.symm_apply_apply]

include ok in
theorem model_eq : model v e = h.model := by
  funext s z δ
  cases z with | op k t ns m =>
    exact congrArg (fun d => Method.fromOut δ _ (L.args k ns) d t m) (decomposition_eq k (ns, δ) ok)

theorem model_ctor (xs : Curried.Args q.2 (L.args i q.1 c)) :
    e i q (Curried.uncurry q.2 _ _ (model v e _ (.ctor i c q.1) q.2) xs) =
      ctor v i q c (args L e i q c xs) := by
  change e i q ((uncurried q.2 _ _) ((uncurried q.2 _ _).symm _) xs) = _
  rw [Equiv.apply_symm_apply]; exact (e i q).apply_symm_apply _

/-- Matching the entire table requires no additional test, projection or
record equations. This uses the Core defaults of `Method.fromOut`. -/
theorem model_eq_iff : model v e = h.model ↔ Preserves h (ctor v) e := by
  refine ⟨fun same i q c xs => ?_, model_eq⟩
  rw [← h.ctor_eq, ← same]; exact model_ctor i q c xs

end Silmaril.Logic.Lem.Datatype.Indexed.Coordinates
