module

public import Silmaril.Proofs.Logic.Lem.Datatype.Indexed.Coordinates.Fields

public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Proofs

open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {L : Labels G heads}
  {D : TypeModel} (h : L.Realizes D) {R : Results heads} (b : L.Branches D R)

theorem preserves_iff (e : Maps L D R) :
    Preserves h b e ↔ (fun i q x => e i q x) = h.fold b := by
  let f := fun i q x => e i q x
  have fields i q c xs : args L e i q c xs =
      (fun j => Label.mapChildren q f (L.slot i c j) (h.ready i c j) (xs j)) :=
    funext fun j => field_apply q e (L.slot i c j) (h.ready i c j) (xs j)
  constructor
  · intro eq
    exact h.fold_unique b f (fun i q c xs => (eq i q c xs).trans (congrArg _ (fields i q c xs)))
  · intro eq i q c xs
    rw [fields]
    change f i q (h.make i q c xs) = _
    rw [show f = h.fold b from eq, h.fold_eq]

theorem representable_iff :
    (∃ e, Preserves h b e) ↔ ∀ i q, Function.Bijective (fold b i q) := by
  constructor
  · rintro ⟨e, ok⟩ i q
    have eq := congrFun (congrFun ((preserves_iff h b e).mp ok) i) q
    have same : fold b i q = (carrier h i q).symm.trans (e i q) := by
      funext x
      change _ = (fun y => e i q y) ((carrier h i q).symm x)
      rw [eq]
      exact congrArg (fold b i q) ((carrier h i q).apply_symm_apply x).symm
    rw [same]
    exact Equiv.bijective _
  · intro ok
    let e : Maps L D R :=
      ⟨h.ready, fun i q => (carrier h i q).trans (Equiv.ofBijective (fold b i q) (ok i q))⟩
    exact ⟨e, (preserves_iff h b e).mpr rfl⟩

private theorem list_reflect {X Y : Type} (f : X → Y) (xs ys : List X)
    (back : ∀ x ∈ xs, ∀ y, f x = f y → x = y) (eq : xs.map f = ys.map f) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using eq
  | cons x xs ih =>
    cases ys with
    | nil => cases eq
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj eq
      exact congrArg₂ List.cons (back x (by simp) y head)
        (ih ys (fun t ht => back t (List.mem_cons_of_mem _ ht)) tail)

private theorem layer_reflect {X Y : Type} {w : Positive.Wrapper} (f : X → Y) (x y : w.Applied X)
    (back : ∀ j z, f (x.2 j) = f z → x.2 j = z) (eq : x.map f = y.map f) : x = y := by
  obtain ⟨s, xs⟩ := x
  obtain ⟨t, ys⟩ := y
  obtain ⟨rfl, same⟩ := Sigma.mk.inj eq
  exact congrArg (Sigma.mk s) (funext fun j => back j (ys j) (congrFun (eq_of_heq same) j))

private theorem field_reflect
    (f : (i : H.Index) → (q : Instance (heads i)) → Carrier D (heads i) q → R i q)
    {p : TypeCtor} (q : Instance p) {s : Field H} (a : Label heads p s) (r : a.Ready D)
    (x y : Val q.2 (a.template.erase q.1))
    (ih : Label.All q (fun i t v => ∀ u, f i t v = f i t u → v = u) a r x)
    (eq : Label.mapChildren q f a r x = Label.mapChildren q f a r y) : x = y := by
  induction a with
  | atom => exact eq
  | child => exact ih y eq
  | prod _ _ u v => exact Prod.ext (u r.1 _ _ ih.1 (congrArg Prod.fst eq)) (v r.2 _ _ ih.2 (congrArg Prod.snd eq))
  | list a t => exact list_reflect (Label.mapChildren q f a r) x y (fun z hz w => t r z w (ih z hz)) eq
  | power d _ t =>
    funext v
    obtain ⟨j, rfl⟩ := (d.equiv D q.1 q.2).surjective v
    exact t r _ _ (ih _) (congrFun eq j)
  | wrap w _ ws a t =>
    apply (Label.unpack q w ws a r.1).injective
    exact layer_reflect (Label.mapChildren q f a r.2) _ _ (fun j z => t r.2 _ z (ih j)) eq

theorem fold_injective_of
    (mono : ∀ i q, Function.Injective (fun t : Σ c, Args L D R i q c => b i q t.1 t.2)) :
    ∀ i q, Function.Injective (h.fold b i q) := by
  let f := h.fold b
  intro i q x
  refine h.inductionOn (fun k t a => ∀ b, f k t a = f k t b → a = b) ?_ i q x
  intro k t c xs ih y eq
  obtain ⟨d, ys, rfl⟩ := h.exhaustive k t y
  dsimp only [f] at eq
  rw [h.fold_eq, h.fold_eq] at eq
  obtain ⟨rfl, es⟩ := Sigma.mk.inj (mono k t (a₁ := ⟨c, _⟩) (a₂ := ⟨d, _⟩) eq)
  exact congrArg (h.make k t c) (funext fun j => field_reflect f t _ _ _ _ (ih j) (congrFun (eq_of_heq es) j))

include h in
theorem fold_injective (v : View L D R) (i : H.Index) (q : Instance (heads i)) :
    Function.Injective (fold (ctor v) i q) := by
  have mono := fold_injective_of h (ctor v) (fun k t => (v k t).symm.injective)
  intro x y eq
  obtain ⟨a, rfl⟩ := (carrier h i q).surjective x
  obtain ⟨b, rfl⟩ := (carrier h i q).surjective y
  exact congrArg (carrier h i q) (mono i q eq)

end Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Proofs
