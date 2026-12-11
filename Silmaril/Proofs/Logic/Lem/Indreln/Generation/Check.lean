module

public import Silmaril.Logic.Lem.Indreln.Generation.Defs
public import Silmaril.Logic.Lem.Indreln.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Proofs

open Core

variable {T : TypeModel} {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

private theorem guards_iff (p : Premise F σ Γ) (ρ : Env δ Γ) (X : Relations T σ δ) :
    guards M δ ρ p = true ∧ (∀ a ∈ calls p, (a.fact M δ ρ).holds X) ↔
      conjunctive p = true ∧ p.holds M δ X ρ := by
  induction p with
  | test _ => simp [guards, calls, conjunctive, Premise.holds]; rfl
  | call _ | either _ _ _ _ => simp [guards, calls, conjunctive, Premise.holds]
  | both _ _ hl hr =>
      simp only [guards, calls, conjunctive, Premise.holds, Bool.and_eq_true, List.forall_mem_append]
      exact and_and_and_comm.trans ((and_congr hl hr).trans and_and_and_comm)

theorem rule_iff (r : Rule F σ) (ρ : Env δ r.locals.types) (X : Relations T σ δ) :
    guards M δ ρ r.premise = true ∧ (∀ j, ((child r j).fact M δ ρ).holds X) ↔
      conjunctive r.premise = true ∧ r.premise.holds M δ X ρ := by
  rw [← guards_iff]
  refine and_congr_right fun _ => ⟨?_, fun h j => h _ (List.get_mem _ j)⟩
  intro h a ha
  obtain ⟨j, rfl⟩ := List.get_of_mem ha
  exact h j

variable {δ} {B : Block F σ} (eqs : EqualArgs T σ δ)

theorem node_iff (k : Slot B) (ρ : Env δ (clause B k).locals.types)
    (sub : ∀ j, Witness T δ B (child (clause B k) j).rel)
    (xs : Args T σ δ (clause B k).head.rel) :
    check M eqs (.node k ρ sub) = some xs ↔
      guards M δ ρ (clause B k).premise = true ∧
      (∀ j, check M eqs (sub j) = some ((child (clause B k) j).fact M δ ρ).2) ∧
      ((clause B k).head.fact M δ ρ).2 = xs := by
  rw [check]
  simp [agrees, and_assoc]
  intro _
  exact and_congr Iff.rfl ⟨Option.some.inj, congrArg some⟩

theorem check_valid {i : Fin m} (v : Witness T δ B i) (xs : Args T σ δ i) :
    check M eqs v = some xs ↔ Valid M v xs := by
  induction v with
  | node k ρ sub ih =>
    rw [node_iff, Valid]
    simp only [← rule_iff]
    exact and_congr ⟨fun h => ⟨h, fun _ => Set.mem_univ _⟩, And.left⟩
      (and_congr (forall_congr' fun j => ih j _) Iff.rfl)

theorem sound {i : Fin m} (w : Witness T δ B i) {xs : Args T σ δ i}
    (h : check M eqs w = some xs) : xs ∈ B.denotes M δ i := by
  induction w with
  | node k ρ sub ih =>
      obtain ⟨hg, hs, rfl⟩ := (node_iff M eqs k ρ sub _).mp h
      apply B.closed_denotes M δ _ (List.get_mem _ k) ρ
      exact ((rule_iff M δ _ ρ _).mp ⟨hg, fun j => ih j (hs j)⟩).2

theorem complete (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {i : Fin m} {xs : Args T σ δ i} (h : xs ∈ B.denotes M δ i) :
    ∃ w : Witness T δ B i, check M eqs w = some xs := by
  let X : Relations T σ δ := fun j => {ys | ∃ w : Witness T δ B j, check M eqs w = some ys}
  refine B.induction M δ (X := X) ?_ i h
  intro r hr ρ hp
  obtain ⟨k, rfl⟩ := List.get_of_mem hr
  obtain ⟨hg, hs⟩ := (rule_iff M δ _ ρ X).mpr ⟨hc _ hr, hp⟩
  let sub := fun j => Classical.choose (hs j)
  exact ⟨.node k ρ sub, (node_iff M eqs k ρ sub _).mpr
    ⟨hg, fun j => Classical.choose_spec (hs j), rfl⟩⟩

end Silmaril.Logic.Lem.Indreln.Generation.Proofs
