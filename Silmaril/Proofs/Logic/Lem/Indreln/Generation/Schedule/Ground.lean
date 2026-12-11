module

public import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Termination

/-! # Every existing descent argument also works for the scheduler -/

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}
  (M : Model F) (eqs : EqualArgs T σ δ) {K : Mask d}

private theorem known_full {a : Ty n} (e : Term F Γ a) (h : ∀ i, K i = true) :
    known K e = true := by
  induction e with
  | var i => exact h i
  | global _ | bool _ => rfl
  | app _ _ ih₁ ih₂ => exact Bool.and_eq_true_iff.mpr ⟨ih₁ h, ih₂ h⟩
  | lam _ ih => exact ih (Fin.cases rfl h)

private theorem query_full (a : Atom F σ Γ) (ρ : @Env n d T δ Γ) (h : ∀ i, K i = true) :
    query M a K ρ = ground (a.fact M δ ρ).2 := by
  funext j
  simp [query, available, known_full _ h, ground, Atom.fact]

private theorem tests_full (p : Premise F σ Γ) (ρ : @Env n d T δ Γ) (h : ∀ i, K i = true) :
    tests M K ρ p = guards M δ ρ p := by
  induction p with
  | test _ => rw [tests, guards, known_full _ h]; rfl
  | call _ | either _ _ => rfl
  | both _ _ hi hj => simp only [tests, guards, hi, hj]

private theorem walk_full {P : ∀ j, Inputs T σ δ j → Prop}
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (js : List (Child (clause B k))) (K : Mask (clause B k).locals.arity)
    (ρ : Env δ (clause B k).locals.types) (sub : Children T δ B (clause B k))
    (finish : Env δ (clause B k).locals.types → List (Env δ (clause B k).locals.types))
    (h : ∀ i, K i = true)
    (hd : ∀ η, guards M δ η (clause B k).premise = true → Fits q ((clause B k).head.fact M δ η).2 →
      ∀ j, P (child (clause B k) j).rel (ground ((child (clause B k) j).fact M δ η).2)) :
    (walk M eqs k q js K ρ sub finish).requests M P := by
  induction js generalizing K ρ sub with
  | nil => rw [walk]; dsimp only; split <;> trivial
  | cons j js ih =>
    rw [walk]; dsimp only
    split
    next he =>
      rw [tests_full M _ _ h, query_full M _ _ h] at he
      obtain ⟨ht, hc⟩ := Bool.and_eq_true_iff.mp he
      have hf : Fits q ((clause B k).head.fact M δ ρ).2 := Option.some.inj (of_decide_eq_true hc)
      refine ⟨?_, fun _ _ => ih _ _ _ (next_full _ _ _ h)⟩
      rw [query_full M _ _ h]
      exact hd ρ ht hf j
    next => trivial

theorem decreases (R : Generation.Ranking (δ := δ) M B) (i : Fin m) (q : Inputs T σ δ i)
    (hq : R.domain i q) :
    Admits M eqs B (fun j p => R.domain j p ∧ R.rank j p < R.rank i q) q := by
  intro k e
  subst i
  obtain ⟨hc, _, hb⟩ := R.bound _ (B.rules.get_mem k) q hq
  have full : ∀ j, initial (clause B k) (present q) j = true :=
    fun j => decide_eq_true (bindings_cover hb j)
  have chosen : order B (clause B k) (present q) = some (List.finRange _) := ite_eq_left full
  refine ⟨hc, automatic _ q (List.finRange _), by simp only [inferPlan, layout, chosen, Option.map_some], ?_⟩
  apply walk_full M eqs k q _ _ _ _ _ full
  exact fun η ht hf => R.descends _ (B.rules.get_mem k) q η hq ht hf

end Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs
