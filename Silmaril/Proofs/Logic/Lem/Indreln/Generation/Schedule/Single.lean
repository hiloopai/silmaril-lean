module

public import Silmaril.Proofs.Logic.Lem.Indreln.Generation.Schedule.Join

/-! # Bounding the number of occurrences in an ordered join -/

public section

namespace Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs

open Core

private theorem short {α β : Type} {xs : List α} {f : α → List β} (h : xs.length ≤ 1)
    (hf : ∀ x ∈ xs, (f x).length ≤ 1) : (xs.flatMap f).length ≤ 1 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simpa using hf x (.head _)
    | cons y xs => simp at h

private theorem unique_branch {α β : Type} {xs : List α} {f : α → List β} {pick : Option α}
    (nd : xs.Nodup) (hf : ∀ x ∈ xs, f x ≠ [] → pick = some x ∧ (f x).length ≤ 1) :
    (xs.flatMap f).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have rest := fun y hy => hf y (List.mem_cons_of_mem _ hy)
    by_cases hx : f x = []
    · simpa only [List.flatMap_cons, hx, List.nil_append] using ih nd.of_cons rest
    · obtain ⟨h, len⟩ := hf x (.head _) hx
      have empty : xs.flatMap f = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro y hy
        by_contra hn
        have e := Option.some.inj (h.symm.trans (rest y hy hn).1)
        exact (List.nodup_cons.mp nd).1 (e.symm ▸ hy)
      simpa only [List.flatMap_cons, empty, List.append_nil] using len

private theorem combinations_short {k : Nat} {α : Fin k → Type} (f : ∀ j, List (α j))
    (h : ∀ j, (f j).length ≤ 1) : (combinations f).length ≤ 1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    apply short (h 0)
    intro x _
    rw [List.length_map]
    exact ih _ (fun j => h j.succ)

variable {F : Fragment} {n m : Nat} {σ : Signature n m}
  {T : TypeModel} {δ : TyEnv n} {B : Block F σ} {i : Fin m}
  (M : Model F) (eqs : EqualArgs T σ δ)

private theorem walk_short {rec : Search T δ B}
    (ok : ∀ j q ws, rec j q = .ok ws → ws.length ≤ 1)
    (k : Slot B) (q : Inputs T σ δ (clause B k).head.rel)
    (js : List (Child (clause B k))) (K ρ sub finish)
    (hs : ∀ j, (sub j).length ≤ 1) (hr : ∀ v, (finish v).length ≤ 1)
    {ws} (h : (walk M eqs k q js K ρ sub finish).eval M eqs rec q = .ok ws) : ws.length ≤ 1 := by
  induction js generalizing K ρ sub ws with
  | nil =>
    rw [walk] at h; dsimp only at h; split at h
    · cases Except.ok.inj h
      apply le_trans (List.length_filter_le _ _)
      apply short (hr ρ)
      intro η _
      rw [List.length_map]
      exact combinations_short _ hs
    · cases Except.ok.inj h; exact Nat.zero_le _
  | cons j js ih =>
    rw [walk] at h; dsimp only at h; split at h
    · obtain ⟨as, ha, hb⟩ := bind_ok h
      obtain ⟨g, hg, rfl⟩ := collect_ok hb
      apply short (ok _ _ _ ha)
      intro w hw
      apply ih _ _ _ _ (hg w hw)
      intro l
      by_cases e : l = j
      · subst l; rw [Function.update_self]; exact le_rfl
      · rw [Function.update_of_ne e]; exact hs l
    · cases Except.ok.inj h; exact Nat.zero_le _

theorem runWith_short {plan : Planner T δ B} (single : SingleBranch plan)
    {fuel : Nat} {q : Inputs T σ δ i} {ws} (h : runWith M eqs plan fuel i q = .ok ws) :
    ws.length ≤ 1 := by
  obtain ⟨pick, hp⟩ := single
  induction fuel generalizing i with
  | zero => cases h
  | succ t ih =>
    obtain ⟨g, hg, rfl⟩ := collect_ok h
    apply unique_branch (pick := pick i q) (List.nodup_finRange _)
    intro k hk hn
    have he := hg k hk
    unfold branchWith at he
    split at he
    · subst i
      unfold stepWith at he
      dsimp only at he
      split at he
      · split at he
        next p hh =>
          unfold Recipe.start at he
          split at he
          · exact (hn (Except.ok.inj he).symm).elim
          next ρ hs =>
            obtain ⟨chosen, one⟩ := hp k q p hh (by rw [hs]; rfl)
            exact ⟨chosen, walk_short M eqs (fun _ _ _ h => ih h) k q p.order p.mask ρ
              (fun _ => []) p.finish (fun _ => Nat.zero_le _) one he⟩
        next => cases he
      · cases he
    · exact (hn (Except.ok.inj he).symm).elim

end Silmaril.Logic.Lem.Indreln.Generation.Schedule.Proofs
