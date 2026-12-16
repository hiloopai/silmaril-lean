module

public import Silmaril.SSA.ImplementationDerivations.Generators.Defs

/-! Generator-wise proofs of effect substitution. -/

public section

namespace SSA.Ref.ImplementationDerivations.Generators.Proofs

open scoped Computability

variable {α β : Type}

theorem actions_covered [DecidableEq β] (h : α → Finset β) {R : α → α → Prop} {Q : β → β → Prop}
    (compat : ∀ a b, R a b → Covered Q (h a) (h b)) {s t : Finset α} (le : Covered R s t) :
    Covered Q (actions h s) (actions h t) := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, hab⟩ := le a ha
  obtain ⟨y, hy, hxy⟩ := compat a b hab x hxa
  exact ⟨y, Finset.mem_biUnion.mpr ⟨b, hb, hy⟩, hxy⟩

variable (h : α → Language β) (L M : Language α)

private theorem mem (w : List β) : w ∈ language h L ↔ ∃ x ∈ L, w ∈ (x.map h).prod := Iff.rfl

private theorem one : language h 1 = 1 := by
  ext w
  simp [mem, Language.mem_one]

private theorem add : language h (L + M) = language h L + language h M := by
  ext w
  simp only [mem, Language.mem_add, or_and_right, exists_or]

private theorem mul : language h (L * M) = language h L * language h M := by
  ext w
  simp only [mem, Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, hw⟩
    rw [List.map_append, List.prod_append, Language.mem_mul] at hw
    obtain ⟨u, hu, v, hv, eq⟩ := hw
    exact ⟨u, ⟨x, hx, hu⟩, v, ⟨y, hy, hv⟩, eq⟩
  · rintro ⟨u, ⟨x, hx, hu⟩, v, ⟨y, hy, hv⟩, rfl⟩
    refine ⟨x ++ y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [List.map_append, List.prod_append]
    exact Language.append_mem_mul hu hv

private theorem pow (n : ℕ) : language h (L ^ n) = language h L ^ n := by
  induction n with
  | zero => rw [pow_zero, one, pow_zero]
  | succ _ ih => rw [pow_succ, mul, ih, pow_succ]

private theorem star : language h L∗ = (language h L)∗ := by
  ext w
  simp only [Language.kstar_eq_iSup_pow, Language.mem_iSup, ← pow, mem]
  constructor
  · rintro ⟨x, ⟨n, hx⟩, hw⟩
    exact ⟨n, x, hx, hw⟩
  · rintro ⟨n, x, hx, hw⟩
    exact ⟨x, ⟨n, hx⟩, hw⟩

theorem regex_matches (f : α → RegularExpression β) (t : RegularExpression α) :
    (regex f t).matches' = language (fun a => (f a).matches') t.matches' := by
  induction t
  case zero =>
    ext w
    change False ↔ ∃ x, False ∧ _
    simp
  case char a =>
    ext w
    change w ∈ (f a).matches' ↔ ∃ x, x = [a] ∧ _
    simp
  all_goals simp only [regex, RegularExpression.matches', one, add, mul, star, *]

end SSA.Ref.ImplementationDerivations.Generators.Proofs
