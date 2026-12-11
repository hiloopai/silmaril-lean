module

public import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Join

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs

open Core

variable {F : Fragment} {n m : Nat} {σ : Signature n m}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}
  (M : Model F) (eqs : EqualArgs T σ δ)

private def Exact (rec : Search T δ B) : Prop :=
  ∀ i q ws, rec i q = .ok ws → ∀ w, w ∈ ws ↔ Accepts M q w

theorem conclusion_eq (w : Witness T δ B i) {xs} (h : Valid M w xs) :
    conclusion M w = xs := by
  cases w
  exact h.2.2

private theorem walk_complete {rec : Search T δ B} (ok : Exact M rec)
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (η : Env δ (clause B k).locals.types) (u : ∀ j, Witness T δ B (child (clause B k) j).rel)
    (good : Accepts M q (.node k η u))
    (js : List (Child (clause B k))) (K : Mask (clause B k).locals.arity)
    (ρ : Env δ (clause B k).locals.types) (sub : Children T δ B (clause B k))
    (finish : Env δ (clause B k).locals.types → List (Env δ (clause B k).locals.types))
    (he : Agrees K ρ η) (hs : ∀ j, j ∉ js → u j ∈ sub j)
    (hc : ∀ v, Agrees (js.foldl (next (clause B k)) K) v η → η ∈ finish v)
    {ws} (h : (walk M eqs k q js K ρ sub finish).eval M eqs rec q = .ok ws) :
    Witness.node k η u ∈ ws := by
  obtain ⟨xs, hv, hf⟩ := good
  have good : Accepts M q (.node k η u) := ⟨xs, hv, hf⟩
  obtain ⟨hg, _, rfl⟩ := (node_iff M eqs k η u xs).mp ((check_valid M eqs _ xs).mpr hv)
  induction js generalizing K ρ sub ws with
  | nil =>
    rw [walk] at h
    dsimp only at h
    rw [tests_of_agrees M he _ hg, compatible_of_fits eqs (query_fits M (clause B k).head he) hf] at h
    cases Except.ok.inj h
    exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨η, hc ρ he, List.mem_map_of_mem
      ((mem_combinations sub u).mpr (fun j => hs j List.not_mem_nil))⟩, (accepts_iff M eqs q _).mpr good⟩
  | cons j js ih =>
    rw [walk] at h
    dsimp only at h
    rw [tests_of_agrees M he _ hg, compatible_of_fits eqs (query_fits M (clause B k).head he) hf] at h
    obtain ⟨as, ha, hb⟩ := bind_ok h
    obtain ⟨g, hh, rfl⟩ := collect_ok hb
    have valid := hv.2.1 j
    have hu : u j ∈ as := (ok _ _ _ ha _).mpr ⟨_, valid, query_fits M _ he⟩
    refine List.mem_flatMap.mpr ⟨u j, hu, ih _ _ _ ?_ ?_ hc (hh _ hu)⟩
    · exact learn_agrees M (child (clause B k) j) (ground (conclusion M (u j))) he
        (conclusion_eq M _ valid)
    · intro l hl
      by_cases e : l = j
      · subst l; rw [Function.update_self]; exact List.mem_singleton_self _
      · rw [Function.update_of_ne e]
        exact hs l (by simp only [List.mem_cons, e, hl, or_self, not_false_eq_true])

variable {plan : Planner T δ B}

theorem runWith_sound {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : runWith M eqs plan fuel i q = .ok ws) (w : Witness T δ B i) (hw : w ∈ ws) : Accepts M q w := by
  cases fuel with
  | zero => cases h
  | succ t =>
    obtain ⟨g, hg, rfl⟩ := collect_ok h
    obtain ⟨k, hk, hw⟩ := List.mem_flatMap.mp hw
    have he := hg k hk
    unfold branchWith at he
    split at he
    · subst i
      unfold stepWith at he
      dsimp only at he
      split at he
      · split at he
        · exact join_sound M eqs _ _ _ he w hw
        · cases he
      · cases he
    · rw [← Except.ok.inj he] at hw
      exact (List.not_mem_nil hw).elim

private theorem step_complete (complete : Complete M plan) {rec : Search T δ B} (ok : Exact M rec)
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel) {ws}
    (h : stepWith M eqs plan rec k q = .ok ws) :
    ∀ η u, Accepts M q (.node k η u) → Witness.node k η u ∈ ws := by
  unfold stepWith at h
  dsimp only at h
  split at h
  next =>
    split at h
    next p hp =>
      intro η u good
      obtain ⟨xs, hv, hf⟩ := good
      obtain ⟨hg, _, hx⟩ := (node_iff M eqs k η u xs).mp ((check_valid M eqs _ xs).mpr hv)
      obtain ⟨perm, recover⟩ := complete k q p hp
      obtain ⟨⟨ρ, seed, agree⟩, finish⟩ := recover η hg (hx.symm ▸ hf)
      rw [Recipe.start, seed] at h
      apply walk_complete M eqs ok k q η u ⟨xs, hv, hf⟩ p.order _ ρ _ _ agree _ finish h
      exact fun j hn => (hn (perm.mem_iff.mpr (List.mem_finRange j))).elim
    next => cases h
  next => cases h

private theorem run_exact (complete : Complete M plan) (fuel : Nat) : Exact M (runWith M eqs plan fuel) := by
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ t ih =>
    intro i q ws h w
    refine ⟨runWith_sound M eqs h w, ?_⟩
    obtain ⟨g, hg, rfl⟩ := collect_ok h
    cases w with
    | node k η u =>
      intro hw
      have hk := List.mem_finRange k
      have he := hg k hk
      simp only [branchWith, ↓reduceDIte] at he
      exact List.mem_flatMap.mpr ⟨k, hk, step_complete M eqs complete ih k q he η u hw⟩

theorem runWith_iff (complete : Complete M plan) {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : runWith M eqs plan fuel i q = .ok ws)
    (w : Witness T δ B i) : w ∈ ws ↔ ∃ xs, Valid M w xs ∧ Fits q xs :=
  run_exact M eqs complete fuel i q ws h w

theorem conclusionsWith_iff (complete : Complete M plan) (hc : ∀ r ∈ B.rules, conjunctive r.premise = true)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : runWith M eqs plan fuel i q = .ok ws) (xs : Args T σ δ i) :
    xs ∈ ws.map (conclusion M) ↔ xs ∈ B.denotes M δ i ∧ Fits q xs := by
  rw [List.mem_map, ← valid_iff M hc]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨ys, hy, hf⟩ := (runWith_iff M eqs complete h w).mp hw
    rw [conclusion_eq M w hy]
    exact ⟨⟨w, hy⟩, hf⟩
  · rintro ⟨⟨w, hw⟩, hf⟩
    exact ⟨w, (runWith_iff M eqs complete h w).mpr ⟨xs, hw, hf⟩, conclusion_eq M w hw⟩

theorem runWith_derivations {fuel : Nat} {q : Inputs T σ δ i} {ws}
    (h : runWith M eqs plan fuel i q = .ok ws) {d : Nat} (hd : fuel ≤ d) :
    derivationsWith M plan d i q = ws := by
  induction fuel generalizing i d with
  | zero => cases h
  | succ t ih =>
    cases d with
    | zero => cases hd
    | succ d =>
      obtain ⟨g, hg, rfl⟩ := collect_ok h
      rw [derivationsWith]
      apply List.flatMap_congr
      intro k hk
      have he := hg k hk
      unfold branchWith at he
      split at he
      · subst i
        simp only [↓reduceDIte]
        unfold stepWith at he
        dsimp only at he
        split at he
        next =>
          split at he
          next js hj =>
            rw [hj]
            have e : (fun _ => Classical.typeDecidableEq _) = eqs := Subsingleton.elim _ _
            rw [e]
            exact join_paths M eqs (fun _ _ _ hx => ih hx (Nat.le_of_succ_le_succ hd)) q _ he
          next => cases he
        next => cases he
      · rename_i hn
        rw [dite_eq_right hn]
        exact Except.ok.inj he

end Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs
