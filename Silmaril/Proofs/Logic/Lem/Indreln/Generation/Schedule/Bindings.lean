module

public import Silmaril.Logic.Lem.Indreln.Generation.Schedule.Join
public import Silmaril.Logic.Lem.Indreln.Generation.Search.Thms

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs

open Core

variable {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  {T : TypeModel} {δ : TyEnv n} {K : Mask d} (M : Model F)

theorem eval_known {a : Ty n} (e : Term F Γ a) {ρ η : @Env n d T δ Γ}
    (hk : known K e = true) (h : Agrees K ρ η) : e.eval M δ ρ = e.eval M δ η := by
  induction e with
  | var i => exact h i hk
  | global _ | bool _ => rfl
  | app _ _ hf hx =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hk
    simp only [Term.eval, hf h₁ h, hx h₂ h]
  | lam _ ih =>
    funext x
    apply ih hk
    intro j hj
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact h j hj

theorem present_query (a : Atom F σ Γ) (K : Mask d) (ρ : @Env n d T δ Γ) :
    present (query M a K ρ) = available a K := by
  funext j
  simp only [present, query]
  cases available a K j <;> rfl

theorem query_fits (a : Atom F σ Γ) {ρ η : @Env n d T δ Γ} (h : Agrees K ρ η) :
    Fits (query M a K ρ) (a.fact M δ η).2 := by
  funext j
  unfold query
  split
  · exact eval_known M _ ‹_› h
  · rfl

theorem learn_agrees (a : Atom F σ Γ) (q : Inputs T σ δ a.rel) {ρ η : Env δ Γ}
    (h : Agrees K ρ η) (hq : Fits q (a.fact M δ η).2) :
    Agrees (gain a (present q) K) (learn a q K ρ) η := by
  intro k hk
  unfold learn
  split
  · exact h k ‹_›
  next hn =>
    obtain ⟨j, hj, hv⟩ := of_decide_eq_true ((Bool.or_eq_true_iff.mp hk).resolve_left hn)
    cases he : (List.finRange (σ a.rel).arity).findSome? fun t => (q t).bind (bindVar k (a.args t)) with
    | some y =>
      obtain ⟨_, t, _, _, ht, _⟩ := List.findSome?_eq_some_iff.mp he
      obtain ⟨x, hx, hb⟩ := Option.bind_eq_some_iff.mp ht
      have ev := congrFun hq t
      rw [hx] at ev
      change x = (a.args t).eval M δ η at ev
      subst x
      exact (bindVar_eq M _ η k hb).symm
    | none =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hj
      have hh := List.findSome?_eq_none_iff.mp he j (List.mem_finRange j)
      rw [hx] at hh
      change bindVar k (a.args j) x = none at hh
      have hb := bindVar_some _ k hv x
      rw [hh] at hb
      cases hb

theorem next_full (r : Rule F σ) (K : Mask r.locals.arity) (j : Child r)
    (h : ∀ k, K k = true) : ∀ k, next r K j k = true := by
  intro k; simp only [next, gain, h, Bool.true_or]

private theorem fold_full (r : Rule F σ) (js : List (Child r)) (K : Mask r.locals.arity)
    (h : ∀ k, K k = true) : ∀ k, js.foldl (next r) K k = true := by
  induction js generalizing K with
  | nil => exact h
  | cons j js ih => exact ih _ (next_full r K j h)

theorem order_valid {B : Block F σ} {r : Rule F σ} {input js}
    (h : order B r input = some js) : CoversOrder r input js := by
  unfold order at h
  split at h
  · cases Option.some.inj h
    exact ⟨.refl _, fold_full r _ _ ‹_›⟩
  · simpa using (Option.filter_eq_some_iff.mp h).2

theorem layout_valid {B : Block F σ} {r : Rule F σ} {input js}
    (h : layout B r input = some js) :
    js.Perm (List.finRange _) ∧ ∀ j, remaining r input js j = false → r.locals.types j = .bool := by
  unfold layout at h
  split at h
  next ks hk =>
    cases Option.some.inj h
    obtain ⟨hp, full⟩ := order_valid hk
    exact ⟨hp, fun j hj => Bool.noConfusion ((full j).symm.trans hj)⟩
  next =>
    dsimp only at h
    split at h
    next hb => cases Option.some.inj h; exact ⟨.refl _, hb.2⟩
    next => cases h

private theorem bool_mem {a : Ty n} (h : a = .bool) (v : @Val n T δ a) :
    v ∈ (h.symm ▸ [false, true] : List (@Val n T δ a)) := by
  cases h; cases v
  · exact .head _
  · exact .tail _ (.head _)

theorem candidates_iff {ρ η : @Env n d T δ Γ}
    (hb : ∀ j, K j = false → Γ j = .bool) : η ∈ candidates K ρ ↔ Agrees K ρ η := by
  unfold candidates
  split
  next hf =>
    rw [List.mem_singleton]
    exact ⟨fun e _ _ => congrFun e.symm _, fun h => funext fun j => (h j (hf j)).symm⟩
  next =>
    rw [mem_combinations]
    constructor
    · intro h j hj
      have he := h j
      simp only [hj, ↓reduceIte, List.mem_singleton] at he
      exact he.symm
    · intro h j
      by_cases hj : K j = true
      · simp only [hj, ↓reduceIte, List.mem_singleton]; exact (h j hj).symm
      · have he := hb j (Bool.eq_false_iff.mpr hj)
        rw [ite_eq_right hj, dite_eq_left he]
        exact bool_mem he (η j)

theorem infer_complete (B : Block F σ) : Complete M (inferPlan (δ := δ) B) := by
  intro k q p hp
  obtain ⟨js, hj, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨perm, hb⟩ := layout_valid hj
  refine ⟨perm, fun η _ hf => ⟨⟨_, rfl, ?_⟩, fun _ h => (candidates_iff hb).mpr h⟩⟩
  exact learn_agrees (K := fun _ => false) M _ q (fun _ h => Bool.noConfusion h) hf

end Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs
