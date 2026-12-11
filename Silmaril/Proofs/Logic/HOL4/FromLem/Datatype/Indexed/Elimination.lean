module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Defs
import Silmaril.Logic.HOL4.FromLem.Basic.Thms

public section

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Proofs

open Lem Lem.Datatype
open Lem.Datatype (Header Group)
open Lem.Datatype.Indexed (Carrier Labels)
open Indreln.Binders (global)

variable {H : Header} {G : Group H} {heads : H.Index → Core.TypeCtor} {L : Labels G heads}
  {F : Core.Fragment} (f : Core.Hom L.fragment F) (M : Core.Interpretation F) (V : Family.Supply)

private theorem eval {n l} {Γ : Core.Ctx n l} {t} (z : F.Const ⟨n, t⟩)
    (δ : Core.TyEnv n) (ρ : @Core.Env _ _ M.types δ Γ) :
    letI := M.types
    (global z).eval M.terms δ ρ = M.terms _ z δ := by
  let _ := M.types; exact eq_of_heq (Core.Ref.eval_term _ _ M.terms δ ρ)

variable (i : H.Index) (q : Lem.Datatype.Indexed.Instance (heads i)) (a c : G.Tag i)

private abbrev make : @Core.Val _ M.types q.2 (Payload.type (L.args i q.1 a)) → Carrier M.types (heads i) q :=
  M.terms _ (f _ (.op i a q.1 .make)) q.2
private abbrev test : Carrier M.types (heads i) q → Bool := M.terms _ (f _ (.op i c q.1 .test)) q.2
private abbrev select : Carrier M.types (heads i) q → @Core.Val _ M.types q.2 (Payload.type (L.args i q.1 a)) :=
  M.terms _ (f _ (.op i a q.1 .select)) q.2

private theorem tag_eq (ν : Sizes (heads i).numArity) :
    Family.family.holds M (tag f i ν a c V) ↔
      ∀ δ y, test f M i (ν, δ) c (make f M i (ν, δ) a y) = decide (a = c) := by
  let _ := M.types
  rw [tag, Basic.comparison_iff]
  simp only [node, Core.Term.eval, eval]
  exact ⟨fun ok δ y => ok δ (fun _ => y), fun ok δ ρ => ok δ (ρ 0)⟩

private theorem payload_eq (ν : Sizes (heads i).numArity) :
    Family.family.holds M (payload f i ν a V) ↔
      ∀ δ y, select f M i (ν, δ) a (make f M i (ν, δ) a y) = y := by
  let _ := M.types
  rw [payload, Basic.comparison_iff]
  simp only [node, Core.Term.eval, eval]
  exact ⟨fun ok δ y => ok δ (fun _ => y), fun ok δ ρ => ok δ (ρ 0)⟩

private theorem hit_eq {α : Type} (t : Bool) (u : α) : (if t then some u else none).isSome = t := by
  cases t <;> rfl

variable {f M} {h : L.Realizes M.types} (build : Builds f M h)

include build in
private theorem packed (xs : @Core.Curried.Args _ M.types _ q.2 (L.args i q.1 a)) :
    make f M i q a (Payload.encode q.2 _ xs) = h.make i q a xs := by
  let _ := M.types
  rw [make, build, Payload.decode_encode]

include build in
theorem laws_iff : Laws f V M ↔ Matches f M h := by
  let _ := M.types
  constructor
  · intro ok k t b x
    obtain ⟨a, xs, rfl⟩ := h.exhaustive k t x
    let y := Payload.encode t.2 _ xs
    have chk := (tag_eq f M V k a b t.1).mp (ok.test k t.1 a b) t.2 y
    rw [packed k t a build] at chk
    unfold observe
    dsimp only
    unfold test at chk
    rw [chk, h.test_make]
    by_cases hit : a = b
    · subst b
      simp only [decide_true, ↓reduceIte, h.select_make, Option.some.injEq]
      by_cases empty : (G.layout k a).arity = 0
      · exact funext fun j => (j.cast empty).elim0
      · have get := (payload_eq f M V k a t.1).mp (ok.select k t.1 a empty) t.2 y
        rw [packed k t a build] at get
        unfold select at get
        rw [get]; exact Payload.decode_encode _ _ _
    · simp [hit]
  · intro ok
    have chk k t a (x : Carrier M.types (heads k) t) :
        test f M k t a x = h.test k t a x := by
      have z := congrArg Option.isSome (ok k t a x)
      exact (hit_eq (test f M k t a x) _).symm.trans (z.trans (hit_eq _ _))
    constructor
    · intro k ν a b
      apply (tag_eq f M V k a b ν).mpr
      intro δ y
      rw [chk, make, build, h.test_make]
    · intro k ν a nonempty
      apply (payload_eq f M V k a ν).mpr
      intro δ y
      rw [make, build]
      let x := h.make k (ν, δ) a (Payload.decode δ _ y)
      have z := ok k (ν, δ) a x
      unfold observe at z
      have ht := chk k (ν, δ) a x
      unfold test at ht
      rw [ht] at z
      simp only [x, h.test_make, decide_true, ↓reduceIte, h.select_make, Option.some.injEq] at z
      exact (Payload.encode_decode δ _ nonempty _).symm.trans
        ((congrArg (Payload.encode δ _) z).trans (Payload.encode_decode δ _ nonempty y))

theorem of_reduct (eq : (M.reduct f).terms = h.model) : Builds f M h ∧ Laws f V M := by
  have build : Builds f M h := fun i q a y =>
    congrFun (congrFun (congrFun (congrFun eq _) (.op i a q.1 .make)) q.2) y
  refine ⟨build, (laws_iff V build).mpr ?_⟩
  intro i q a x
  change observe (.id _) (M.reduct f) i q a x = _
  unfold observe; rw [eq]
  dsimp only [Core.Hom.id, Labels.Realizes.model, Method.eval]
  erw [Payload.decode_encode]; rfl

open Lem.Datatype.Indexed.Coordinates

variable {R : Lem.Datatype.Indexed.Results heads} {b : L.Branches M.types R} (v : Decoder b)

include v in
private theorem fields_injective : Function.Injective (foldArgs h b i q c) := by
  intro xs ys eq
  have nodes : h.fold b i q (h.make i q c xs) = h.fold b i q (h.make i q c ys) :=
    (h.fold_eq b i q c xs).trans ((congrArg (b i q c) eq).trans (h.fold_eq b i q c ys).symm)
  exact eq_of_heq ((h.make_iff i q c xs c ys).mp (fold_injective_of h b (Decoder.injective v) i q nodes)).2

theorem reflect_probe (commutes : ∀ i q c x, v.probe i q c (h.fold b i q x) =
    (observe f M i q c x).map (foldArgs h b i q c)) : Matches f M h := by
  intro i q c x
  apply (Option.map_injective (fields_injective i q c v))
  rw [← commutes, probe_fold]; split <;> rfl

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Elimination.Proofs
