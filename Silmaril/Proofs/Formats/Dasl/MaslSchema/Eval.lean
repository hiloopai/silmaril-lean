module

public import Silmaril.Formats.JsonSchema.Thms

/-! Inversion lemmas for short-circuit schema evaluation: when a keyword list, and each keyword
the MASL schemas use, evaluates to `some true`. Stated over the public `JsonSchema` definitions
and its `Thms` header only. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.Dasl.MaslSchema

open Silmaril.Formats.JsonSchema

variable {L : Type} [DecidableEq L] (D : Dialect L) (doc : Document)

theorem early_all_true {xs : List (Option Bool)} :
    Verdict.early .all xs = some true ↔ ∀ x ∈ xs, x = some true := by
  have hle : xs.count (some true) ≤ xs.length := List.count_le_length
  simp only [Verdict.early, Verdict.countEarly, Option.any_none, Bool.false_or, Option.all_none,
    Bool.and_true]
  constructor
  · intro h
    by_cases hlt : xs.count (some true) + xs.count none < xs.length
    · simp [hlt] at h
    · by_cases hge : xs.length ≤ xs.count (some true)
      · have heq : xs.count (some true) = xs.length := Nat.le_antisymm hle hge
        intro x hx
        exact ((List.count_eq_length.mp heq) x hx).symm
      · simp [hlt, hge] at h
  · intro h
    have heq : xs.count (some true) = xs.length :=
      List.count_eq_length.mpr fun x hx => (h x hx).symm
    have hlt : ¬ xs.count (some true) + xs.count none < xs.length := by omega
    simp [heq]

theorem eval_zero (s : Schema) (v : Inst L) : eval D doc 0 s v = none := rfl

theorem eval_bool (n : Nat) (b : Bool) (v : Inst L) : eval D doc (n + 1) (.bool b) v = some b :=
  rfl

/-- A schema object evaluates to `some true` exactly when every keyword does. -/
theorem eval_obj_true {n : Nat} {ks : List Keyword} {v : Inst L} :
    eval D doc (n + 1) (.obj ks) v = some true ↔
      ∀ k ∈ ks, (plan D doc.defs ks k v).bind (Plan.runWith Verdict.early (eval D doc n)) =
        some true := by
  show Verdict.early .all (ks.map fun k =>
      (plan D doc.defs ks k v).bind (Plan.runWith Verdict.early (eval D doc n))) = some true ↔ _
  rw [early_all_true]
  simp

variable {D doc}

omit [DecidableEq L] in
theorem run_const {b : Bool} {ans : Schema → Inst L → Option Bool} :
    (some (Plan.const b : Plan L)).bind (Plan.runWith Verdict.early ans) = some b := by
  cases b <;> rfl

omit [DecidableEq L] in
theorem run_all {qs : List (Schema × Inst L)} {ans : Schema → Inst L → Option Bool} :
    (some (Plan.all qs)).bind (Plan.runWith Verdict.early ans) = some true ↔
      ∀ q ∈ qs, ans q.1 q.2 = some true := by
  show Verdict.early .all (qs.map fun q => ans q.1 q.2) = some true ↔ _
  rw [early_all_true]
  simp only [List.mem_map, forall_exists_index, and_imp]
  exact ⟨fun h q hq => h _ q hq rfl, fun h x q hq he => he ▸ h q hq⟩

omit [DecidableEq L] in
theorem run_not {s : Schema} {v : Inst L} {ans : Schema → Inst L → Option Bool} :
    (some (⟨[(s, v)], .count 0 (some 0)⟩ : Plan L)).bind (Plan.runWith Verdict.early ans) =
      some true ↔ ans s v = some false := by
  show Verdict.early (.count 0 (some 0)) [ans s v] = some true ↔ _
  cases ans s v with
  | none => decide
  | some b => cases b <;> decide

theorem anyOf_two_false {a b : Option Bool} :
    Verdict.early (.count 1 none) [a, b] = some false ↔ a = some false ∧ b = some false := by
  cases a with
  | none => cases b with
    | none => decide
    | some b => cases b <;> decide
  | some a => cases b with
    | none => cases a <;> decide
    | some b => cases a <;> cases b <;> decide

omit [DecidableEq L] in
/-- `properties` on an object: every listed member that is present satisfies its schema. -/
theorem run_properties {ps : List (String × Schema)} {ms : List (String × Inst L)}
    {ans : Schema → Inst L → Option Bool} :
    (some (Plan.all (ps.filterMap fun p => (Inst.lookup ms p.1).map (p.2, ·)))).bind
        (Plan.runWith Verdict.early ans) = some true ↔
      ∀ p ∈ ps, ∀ y, Inst.lookup ms p.1 = some y → ans p.2 y = some true := by
  rw [run_all]
  constructor
  · intro h p hp y hy
    exact h (p.2, y) (List.mem_filterMap.mpr ⟨p, hp, by simp [hy]⟩)
  · intro h q hq
    obtain ⟨p, hp, hq⟩ := List.mem_filterMap.mp hq
    cases hl : Inst.lookup ms p.1 with
    | none => simp [hl] at hq
    | some y =>
      simp only [hl, Option.map_some, Option.some.injEq] at hq
      subst hq
      exact h p hp y hl

omit [DecidableEq L] in
theorem memberAdditional_nil (s : Schema) (m : String × Inst L) :
    memberAdditional D [] [] s m = some [(s, m.2)] := rfl

omit [DecidableEq L] in
theorem additionalQueries_nil (s : Schema) (ms : List (String × Inst L)) :
    additionalQueries D [] [] s ms = some (ms.map fun m => (s, m.2)) := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [additionalQueries, List.mapM_cons, memberAdditional_nil] at ih ⊢
    cases h : ms.mapM (memberAdditional D [] [] s) with
    | none => simp [h] at ih
    | some l =>
      simp only [h, Option.map_some, Option.some.injEq] at ih
      simp [ih]

/-- Lift fuel over a finite family of monotone conditions. -/
theorem uniform_fuel {α : Type} (xs : List α) (Q : Nat → α → Prop)
    (mono : ∀ {n m x}, n ≤ m → Q n x → Q m x) (h : ∀ x ∈ xs, ∃ n, Q n x) :
    ∃ n, ∀ x ∈ xs, Q n x := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := h x (by simp)
    obtain ⟨b, hb⟩ := ih fun y hy => h y (by simp [hy])
    refine ⟨max a b, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact mono (Nat.le_max_left a b) ha
    · exact mono (Nat.le_max_right a b) (hb y hy)

end Silmaril.Proofs.Formats.Dasl.MaslSchema
