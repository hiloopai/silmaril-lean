module

public import Silmaril.Logic.Lem.Indreln.Generation.Mapped.Defs

public section
namespace Silmaril.Logic.Lem.Indreln.Generation.Mapped.Proofs

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ}
  (M : Model F) (D : Demands T δ B) (eqs : EqualArgs T σ δ)

theorem least : IsLeast {X | Closed M D X} (denotes M D) := by
  have below : ∀ X, Closed M D X → denotes M D ≤ X := fun X h _ _ hx => hx X h
  refine ⟨?_, below⟩
  intro k ρ hp hf X hx
  exact hx k ρ ((clause B k).premise.monotone M δ ρ (below X hx) hp)
    (fun f h => hf f h X hx)

theorem empty : denotes M (B := B) (δ := δ) (fun _ _ => []) = B.denotes M δ := by
  have same : {X | Closed M (B := B) (δ := δ) (fun _ _ => []) X} = {X | B.Closed M δ X} := by
    ext X
    refine ⟨fun h r hr ρ p => ?_, fun h k ρ p _ => h _ (List.get_mem _ k) ρ p⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem hr
    exact h k ρ p (by simp)
  have h := least M (B := B) (δ := δ) (fun _ _ => [])
  rw [same] at h
  exact h.unique (B.isLeast M δ)

theorem verify_node (k : Slot B) (ρ : Env δ (clause B k).locals.types)
    (sub : ∀ j, Certificate D (child (clause B k) j).rel)
    (more : ∀ j : Fin (D k ρ).length, Certificate D ((D k ρ).get j).1)
    (xs : Args T σ δ (clause B k).head.rel) :
    verify M D eqs (.node k ρ sub more) = some xs ↔
      guards M δ ρ (clause B k).premise = true ∧
      (∀ j, verify M D eqs (sub j) = some ((child (clause B k) j).fact M δ ρ).2) ∧
      (∀ j, verify M D eqs (more j) = some ((D k ρ).get j).2) ∧
      ((clause B k).head.fact M δ ρ).2 = xs := by
  rw [verify]
  simp [agrees, and_assoc]
  intro _
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨Option.some.inj, congrArg some⟩)

theorem sound {i} (v : Certificate D i) {xs : Args T σ δ i}
    (ok : verify M D eqs v = some xs) : xs ∈ denotes M D i := by
  induction v with
  | node k ρ sub more ih im =>
    obtain ⟨hg, hd, hm, rfl⟩ := (verify_node M D eqs k ρ sub more xs).mp ok
    apply (least M D).1 k ρ ((rule_iff M δ _ ρ _).mp ⟨hg, fun j => ih j (hd j)⟩).2
    intro f hf
    obtain ⟨j, rfl⟩ := List.get_of_mem hf
    exact im j (hm j)

theorem complete (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i} {xs : Args T σ δ i} (hx : xs ∈ denotes M D i) :
    ∃ v, verify M D eqs v = some xs := by
  let X : Relations T σ δ := fun j => {ys | ∃ v, verify M D eqs v = some ys}
  apply hx X
  intro k ρ hp hm
  obtain ⟨hg, hs⟩ := (rule_iff M δ _ ρ X).mpr ⟨hc _ (List.get_mem _ k), hp⟩
  have extra := fun j => hm _ (List.get_mem (D k ρ) j)
  let sub := fun j => Classical.choose (hs j)
  let more := fun j => Classical.choose (extra j)
  exact ⟨.node k ρ sub more, (verify_node M D eqs k ρ sub more _).mpr
    ⟨hg, fun j => Classical.choose_spec (hs j), fun j => Classical.choose_spec (extra j), rfl⟩⟩

variable (test : Fact T σ δ → Bool)

theorem check_node (k : Slot B) (ρ : Env δ (clause B k).locals.types)
    (sub : ∀ j, Witness T δ B (child (clause B k) j).rel)
    (xs : Args T σ δ (clause B k).head.rel) :
    check M D eqs test (.node k ρ sub) = some xs ↔
      guards M δ ρ (clause B k).premise = true ∧
      (∀ j, check M D eqs test (sub j) = some ((child (clause B k) j).fact M δ ρ).2) ∧
      (∀ f ∈ D k ρ, test f = true) ∧
      ((clause B k).head.fact M δ ρ).2 = xs := by
  rw [check]
  simp [agrees, and_assoc, List.all_eq_true]
  intro _
  exact and_congr Iff.rfl (and_congr Iff.rfl ⟨Option.some.inj, congrArg some⟩)

theorem reconstruct (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    (ht : ∀ k ρ f, f ∈ D k ρ → test f = true → f.holds (denotes M D))
    {i} (w : Witness T δ B i) {xs : Args T σ δ i}
    (ok : check M D eqs test w = some xs) :
    ∃ v, forget D v = w ∧ verify M D eqs v = some xs := by
  induction w with
  | node k ρ sub ih =>
    obtain ⟨hg, hd, hm, rfl⟩ := (check_node M D eqs test k ρ sub _).mp ok
    have hs := fun j => ih j (hd j)
    have extra := fun j =>
      let h := List.get_mem (D k ρ) j
      complete M D eqs hc (ht k ρ _ h (hm _ h))
    let sub' := fun j => Classical.choose (hs j)
    let more := fun j => Classical.choose (extra j)
    refine ⟨.node k ρ sub' more, ?_, (verify_node M D eqs k ρ _ _ _).mpr
      ⟨hg, fun j => (Classical.choose_spec (hs j)).2, fun j => Classical.choose_spec (extra j), rfl⟩⟩
    rw [forget]
    exact congrArg (Witness.node k ρ) (funext fun j => (Classical.choose_spec (hs j)).1)

theorem project (ht : ∀ k ρ f, f ∈ D k ρ → f.holds (denotes M D) → test f = true)
    {i} (v : Certificate D i) {xs : Args T σ δ i} (ok : verify M D eqs v = some xs) :
    check M D eqs test (forget D v) = some xs := by
  induction v with
  | node k ρ sub more ih _ =>
    obtain ⟨hg, hd, hm, rfl⟩ := (verify_node M D eqs k ρ sub more xs).mp ok
    rw [forget]
    apply (check_node M D eqs test k ρ _ _).mpr
    refine ⟨hg, fun j => ih j (hd j), fun f h => ht k ρ f h ?_, rfl⟩
    obtain ⟨j, rfl⟩ := List.get_of_mem h
    exact sound M D eqs (more j) (hm j)

end Silmaril.Logic.Lem.Indreln.Generation.Mapped.Proofs
