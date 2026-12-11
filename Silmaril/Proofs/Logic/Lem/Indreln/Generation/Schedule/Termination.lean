module

public import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Search

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}
  (M : Model F) (eqs : EqualArgs T σ δ) {P : ∀ j, Inputs T σ δ j → Prop}

variable {plan : Planner T δ B}

private theorem join_total (fuel : Nat) (q : Inputs T σ δ i) (u : Join T δ B i)
    (ok : ∀ j p, P j p → ∃ ws, runWith M eqs plan fuel j p = .ok ws)
    (hr : u.requests M P) : ∃ ws, u.eval M eqs (runWith M eqs plan fuel) q = .ok ws := by
  induction u with
  | finish _ => exact ⟨_, rfl⟩
  | ask j p more ih =>
    obtain ⟨ws, hw⟩ := ok j p hr.1
    rw [Join.eval, hw]
    apply collect_total
    exact fun w h => ih w (hr.2 w (runWith_sound M eqs hw w h))

private theorem admits_total (fuel : Nat) (q : Inputs T σ δ i)
    (ok : ∀ j p, P j p → ∃ ws, runWith M eqs plan fuel j p = .ok ws)
    (hr : AdmitsWith M eqs plan P q) : ∃ ws, runWith M eqs plan (fuel+1) i q = .ok ws := by
  apply collect_total
  intro k _
  unfold branchWith
  split
  · subst i
    obtain ⟨hc, js, hj, h⟩ := hr k rfl
    simp only [stepWith, hc, ↓reduceIte, hj]
    exact join_total M eqs fuel q _ ok h
  · exact ⟨_, rfl⟩

theorem terminatesWith (R : RankingWith M eqs plan) (fuel : Nat) (q : Inputs T σ δ i)
    (hq : R.domain i q) (hf : R.rank i q < fuel) : ∃ ws, runWith M eqs plan fuel i q = .ok ws := by
  induction fuel generalizing i with
  | zero => omega
  | succ t ih =>
    apply admits_total M eqs t q _ (R.decreases i q hq)
    intro j p hp
    exact ih p hp.1 (lt_of_lt_of_le hp.2 (Nat.le_of_lt_succ hf))

private theorem walk_requests (offers : Offers σ)
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (js : List (Child (clause B k))) (K : Mask (clause B k).locals.arity)
    (ρ : Env δ (clause B k).locals.types) (sub : Children T δ B (clause B k))
    (finish : Env δ (clause B k).locals.types → List (Env δ (clause B k).locals.types))
    (h : follows offers (clause B k) K js = true) :
    (walk M eqs k q js K ρ sub finish).requests M (fun j p => offers j (present p) = true) := by
  induction js generalizing K ρ sub with
  | nil => rw [walk]; dsimp only; split <;> trivial
  | cons j js ih =>
    rw [walk]
    dsimp only
    split
    · obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
      refine ⟨?_, fun _ _ => ih _ _ _ hb⟩
      simpa only [present_query] using ha
    · trivial

theorem bounded_total (t : Nat) (q : Inputs T σ δ i)
    (h : bounded B t i (present q) = true) {fuel : Nat} (hf : t ≤ fuel) :
    ∃ ws, run M eqs B fuel i q = .ok ws := by
  induction t generalizing fuel i with
  | zero => cases h
  | succ t ih =>
    cases fuel with
    | zero => cases hf
    | succ d =>
      apply admits_total M eqs (plan := inferPlan B) d q (fun _ p hp => ih p hp (Nat.le_of_succ_le_succ hf))
      intro k e
      subst i
      have hh := List.all_eq_true.mp h (clause B k) (B.rules.get_mem k)
      simp only [↓reduceDIte, Bool.and_eq_true, Option.any_eq_true] at hh
      obtain ⟨hc, js, hj, hr⟩ := hh
      refine ⟨hc, automatic _ q js, by simp only [inferPlan, hj, Option.map_some], ?_⟩
      exact walk_requests M eqs _ k q js _ _ _ _ hr

variable (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)

private theorem no_calls (K ρ sub finish) :
    (walk M eqs k q [] K ρ sub finish).requests M P := by
  rw [walk]; dsimp only; split <;> trivial

theorem requests_nil (p : Recipe T δ (clause B k)) (h : p.order = []) :
    (p.start M eqs k q).requests M P := by
  unfold Recipe.start; split
  · trivial
  · rw [h]; exact no_calls M eqs k q _ _ _ _

theorem requests_one (p : Recipe T δ (clause B k)) (j : Child (clause B k)) (h : p.order = [j])
    (ok : ∀ ρ, p.seed = some ρ → P _ (query M (child (clause B k) j) p.mask ρ)) :
    (p.start M eqs k q).requests M P := by
  unfold Recipe.start; split
  · trivial
  next ρ hp =>
    rw [h, walk]; dsimp only; split
    · exact ⟨ok _ hp, fun _ _ => no_calls M eqs k q _ _ _ _⟩
    · trivial

end Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs
