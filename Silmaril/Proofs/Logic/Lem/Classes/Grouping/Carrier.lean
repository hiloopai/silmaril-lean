module

public import Silmaril.Logic.Lem.Classes.Grouping.Source
public import Silmaril.Logic.Lem.TupleShape.Thms

public section
namespace Silmaril.Logic.Lem.Classes.Grouping.Proofs
open Core
open TupleShape (Valid lower nest)

variable {n : Nat}

private theorem marks_carrier {e : Surface.ExprNode} {a b : Ty n} (h : Marks e a b) :
    Valid b ∧ lower b = a := by
  refine @Marks.rec n (fun _ a b _ => Valid b ∧ lower b = a)
    (fun es a bs _ => ∃ x xs, bs = x :: xs ∧ es.length = bs.length ∧
      (∀ y ∈ bs, Valid y) ∧ nest Ty.prod (lower x) (xs.map lower) = a) ?_ ?_ ?_ ?_ ?_ ?_ ?_ e a b h
  · intro _ _ h
    exact TupleShape.ordinary (TupleShape.clear_ordinary h)
  · intro _ _ _ _ _ ih; exact ih
  · intro _ _ _ _ _ ih; exact ih
  · rintro e f es a bs _ _ ⟨x, xs, rfl, len, ok, eq⟩
    cases xs with
    | nil => simp at len
    | cons y ys =>
      exact ⟨(TupleShape.valid_tuple _).mpr ⟨by simp, ok⟩, (TupleShape.lower_tuple x y ys).trans eq⟩
  · intro x xs a b _ _ ih
    obtain ⟨ok, eq⟩ := ih x (by simp)
    exact ⟨ok, congrArg Ty.list eq⟩
  · intro e a b _ ih
    exact ⟨b, [], rfl, rfl, by simpa using ih.1, ih.2⟩
  · rintro e f es a b t ts _ _ ih ⟨x, xs, rfl, len, ok, eq⟩
    refine ⟨b, _, rfl, congrArg Nat.succ len, List.forall_mem_cons.mpr ⟨ih.1, ok⟩, ?_⟩
    simp only [List.map_cons, nest, ih.2, eq]

theorem observed_carrier {es : List Surface.Expr} {a b : Ty n} (h : Observed es a b) :
    Valid b ∧ lower b = a := by
  rcases h with ⟨ha, rfl⟩ | ⟨_, ne, all⟩
  · exact TupleShape.ordinary (TupleShape.clear_ordinary ha)
  · cases es with
    | nil => contradiction
    | cons x xs => exact marks_carrier (all x (by simp))

private theorem split_product (a : Ty n) (ok : TupleShape.Ordinary a) :
    ∃ x xs, components a = x :: xs ∧ (∀ y ∈ x :: xs, Valid y) ∧ nest Ty.prod (lower x) (xs.map lower) = a := by
  induction a with
  | prod a b _ ih =>
    obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨x, xs, eq, valid, same⟩ := ih hb
    obtain ⟨va, ea⟩ := TupleShape.ordinary ha
    exact ⟨a, x :: xs, by rw [components, eq], List.forall_mem_cons.mpr ⟨va, valid⟩, by simp [nest, ea, same]⟩
  | _ => exact ⟨_, [], rfl, by simpa using (TupleShape.ordinary ok).1, (TupleShape.ordinary ok).2⟩

private theorem head_carrier (a : Ty n) (ok : TupleShape.Ordinary a) :
    Valid (indexHead a) ∧ lower (indexHead a) = a := by
  cases a with
  | prod x y =>
    obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨z, zs, eq, valid, same⟩ := split_product y hy
    obtain ⟨vx, ex⟩ := TupleShape.ordinary hx
    change Valid (tuple (x :: components y)) ∧ lower (tuple (x :: components y)) = .prod x y
    rw [eq]
    exact ⟨(TupleShape.valid_tuple _).mpr ⟨by simp, List.forall_mem_cons.mpr ⟨vx, valid⟩⟩,
      by rw [TupleShape.lower_tuple]; simp only [List.map_cons, nest, ex, same]⟩
  | _ => exact TupleShape.ordinary ok

theorem index_carrier (r : Profile) (ok : TupleShape.Ordinary r.spec.plain.body) :
    Valid (index r).spec.plain.body ∧ lower (index r).spec.plain.body = r.spec.plain.body :=
  head_carrier _ ok

variable {F : Fragment} {rs : List (Entry F)} {keys : List (Entry (origins F))}

private theorem original (h : Table rs keys) {r} (mem : r ∈ keys) :
    ∃ (o : Entry F) (ok : (index o.profile).Valid), TupleShape.Ordinary o.profile.spec.plain.body ∧
      r = indexed o ok := by
  induction h with
  | nil => cases mem
  | cons o v ok _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨o, v, ok, rfl⟩
    · exact ih rest

theorem restorable (h : Table rs keys) {g : Goal n} {e : Evidence (origins F) g} (s : Selected keys e) :
    ∃ q : Evidence F (carrier g), Restores e q := by
  induction s with
  | need p => exact ⟨.need p, .need p⟩
  | @use g r σ eq xs _ before _ ih =>
    obtain ⟨l, t, seen, _⟩ := before
    obtain ⟨o, valid, ok, rfl⟩ := original h (r := r) (by simp [seen])
    let τ : o.Args n := fun i => lower (σ i)
    have res : o.result τ = carrier g := by
      rw [← eq]
      change Goal.mk _ _ = Goal.mk _ (lower (((index o.profile).spec.plain.body).subst σ))
      erw [TupleShape.lower_subst, (index_carrier o.profile ok).2]
      rfl
    let ys : ∀ i, Evidence F (o.premise τ i) := fun i => (ih i).choose
    exact ⟨.use o τ res ys, .use _ σ eq τ res rfl xs ys (fun i => (ih i).choose_spec)⟩

end Silmaril.Logic.Lem.Classes.Grouping.Proofs
