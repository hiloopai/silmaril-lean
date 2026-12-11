module

public import Silmaril.Logic.Lem.Recursion.Spine.Search.Defs
import Silmaril.Logic.Lem.Core.Library.Thms

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.Search.Proofs
open Core Pattern Searcher

variable {F : Fragment} {a k v : Ty 0} {I : TypeModel} {O : @Observations I} {M : @Model I F}
  (u : Searcher (O := O) M a k v) (δ : TyEnv 0) (q : Val δ k)

private theorem image (x : Val δ a) (z : Val δ k) (y : Val δ v) :
    x = u.make.value M δ (z, y) ↔ u.accepts.value M δ x = true ∧ u.extract.value M δ x = (z, y) :=
  u.view.law δ ((emptyEnv δ).push x) (.var 0) (z, y)

theorem candidate_iff (x : Val δ a) (y : Val δ v) :
    u.candidate δ q x = some y ↔ u.Hit δ x q y := by
  constructor
  · intro h
    unfold candidate at h
    split at h
    · rename_i tag
      dsimp only at h
      split at h
      · rename_i pass
        have same := Option.some.inj h
        subst y
        exact ⟨(u.extract.value M δ x).1, (image u δ _ _ _).mpr ⟨tag, rfl⟩, pass⟩
      · contradiction
    · contradiction
  · rintro ⟨z, mem, pass⟩
    obtain ⟨tag, exactPair⟩ := (image u δ x z y).mp mem
    change u.guardTerm.value M δ q z = true at pass
    simp only [candidate, tag, exactPair, pass, ↓reduceIte]

theorem scan_iff (xs : List (Val δ a)) (y : Val δ v) :
    u.scan δ xs q = some y ↔ u.Finds δ q xs y := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons x xs ih =>
    cases e : u.candidate δ q x with
    | none =>
      have no : ¬ ∃ z, u.Hit δ x q z := by simp [← candidate_iff, e]
      rw [show u.scan δ (x :: xs) q = u.scan δ xs q by simp [scan, List.findSome?, e], ih]
      exact ⟨.next no, fun h => by cases h with
        | found hit => exact (no ⟨_, hit⟩).elim
        | next _ h => exact h⟩
    | some z =>
      have hit := (candidate_iff u δ q x z).mp e
      rw [show u.scan δ (x :: xs) q = some z by simp [scan, List.findSome?, e]]
      refine ⟨fun h => (Option.some.inj h) ▸ .found hit, fun h => ?_⟩
      cases h with
      | found hy => exact e.symm.trans ((candidate_iff ..).mpr hy)
      | next no _ => exact (no ⟨_, hit⟩).elim

private theorem seed_eq : u.seed.value M δ q = (v.denote δ).point := by
  simp only [seed, Term.value, Optional.defaultTerm, Term.eval, Includes.eval, Data.eval_fst, Lists.eval_nil]
  rfl

theorem step_eq (x : Val δ a) (f : Val δ (.arr k v)) :
    u.step.value M δ x f q = (u.candidate δ q x).getD (f q) := by
  unfold step Term.value
  simp only [Term.eval, Ordered.weaken_eval, Includes.eval, Data.eval_fst, Data.eval_snd]
  let pair := u.extract.value M δ x
  let hit : Bool := u.accepts.value M δ x
  let pass : Val δ k → Bool := fun r => u.guardTerm.value M δ r pair.1
  change (if hit then (fun r => (if pass r then (fun _ => pair.2) else f) r) else f) q =
    (if hit then (if pass q then some pair.2 else none) else none).getD (f q)
  by_cases yes : hit = true <;> by_cases ok : pass q = true <;> simp [yes, ok]

theorem cons_iff (f : Val δ (type a k v)) :
    (fun x xs => f (x :: xs)) = (fun x xs => u.step.value M δ x (f xs)) ↔ u.Equations δ f := by
  refine funext_iff.trans (forall_congr' fun x => funext_iff.trans (forall_congr' fun xs =>
    funext_iff.trans (forall_congr' fun q => ?_)))
  simp only [step_eq, ← candidate_iff]
  cases u.candidate δ q x <;> simp

theorem value (xs : List (Val δ a)) :
    u.body.value M δ xs q = (u.scan δ xs q).getD (v.denote δ).point := by
  have eq : u.body.value M δ = List.foldr (u.step.value M δ) (u.seed.value M δ) := by
    simp only [body, Term.value, Term.eval]
    erw [u.lists.eval, Lists.eval_foldr]
  rw [eq]
  induction xs with
  | nil => exact seed_eq u δ q
  | cons x xs ih =>
    erw [List.foldr_cons, step_eq, ih]
    cases e : u.candidate δ q x <;> simp [scan, List.findSome?, e]

theorem completion (f : Val δ (type a k v)) :
    u.Equations δ f ↔ ∀ xs r, f xs r = (u.scan δ xs r).getD (f [] r) := by
  constructor
  · intro law xs r
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hit, skip⟩ := law x xs r
      cases e : u.candidate δ r x with
      | none =>
        have no : ¬ ∃ y, u.Hit δ x r y := by simp [← candidate_iff, e]
        rw [skip no, ih]
        simp [scan, List.findSome?, e]
      | some y =>
        rw [hit y ((candidate_iff ..).mp e)]
        simp [scan, List.findSome?, e]
  · intro law x xs r
    constructor
    · intro y hit
      rw [law (x :: xs) r]
      simp [scan, List.findSome?, (candidate_iff ..).mpr hit]
    · intro no
      have miss : u.candidate δ r x = none := by
        cases e : u.candidate δ r x with
        | none => rfl
        | some y => exact (no ⟨y, (candidate_iff ..).mp e⟩).elim
      rw [law (x :: xs) r, law xs r]
      simp [scan, List.findSome?, miss]

theorem returns (xs : List (Val δ a)) (y : Val δ v) :
    u.body.value M δ xs q = y ↔
      u.Finds δ q xs y ∨ ((¬ ∃ z, u.Finds δ q xs z) ∧ y = (v.denote δ).point) := by
  rw [value]
  simp only [← scan_iff]
  cases u.scan δ xs q <;> simp [eq_comm]

theorem on_ctor (z : Val δ k) (y : Val δ v) (xs : List (Val δ a)) :
    u.body.value M δ (u.make.value M δ (z, y) :: xs) q =
      if (show Bool from u.guardTerm.value M δ q z) then y else u.body.value M δ xs q := by
  rw [value, value]
  obtain ⟨tag, pair⟩ := (image u δ _ z y).mp rfl
  simp only [scan, List.findSome?, candidate, tag, pair, ↓reduceIte]
  erw [pair]
  by_cases ok : u.guardTerm.value M δ q z = true <;> simp [ok]

theorem point_iff (f : Val δ (type a k v)) :
    f = u.body.value M δ ↔ u.Equations δ f ∧ ∀ r, f [] r = (v.denote δ).point := by
  have nil (r) : u.body.value M δ [] r = (v.denote δ).point := value u δ r []
  constructor
  · rintro rfl
    exact ⟨(completion u δ _).mpr fun xs r => by rw [nil]; exact value u δ r xs, nil⟩
  · rintro ⟨law, empty⟩
    refine funext fun (xs : List (Val δ a)) => funext fun (r : Val δ k) => ?_
    refine ((completion u δ f).mp law xs r).trans ?_
    rw [empty]
    exact (value u δ r xs).symm

end Silmaril.Logic.Lem.Recursion.Spine.Search.Proofs
