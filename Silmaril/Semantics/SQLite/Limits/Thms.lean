module

public import Silmaril.Semantics.SQLite.Limits.Metrics.Defs

/-!
# Limit Profile Theorems

Monotonicity of `WithinLimits` under `Relaxes`, structural preservation
under embeddings, and decidability/reflection properties.
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

private theorem checkMetric_mono {m : Option Nat} {a b : Nat}
    (hab : a ≤ b) (h : checkMetric m a = true) : checkMetric m b = true := by
  cases m with
  | none => simp [checkMetric]
  | some n => simp [checkMetric] at h ⊢; exact Nat.le_trans h hab

/-- **Monotonicity**: if metrics are within a stricter profile and
    the wider profile relaxes it, the metrics are within the wider
    profile. This is the key property for limit subsumption. -/
theorem WithinLimits.mono {m : FragmentMetrics} {stricter wider : LimitProfile}
    (h : WithinLimits m stricter) (rel : wider.Relaxes stricter) :
    WithinLimits m wider := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨checkMetric_mono rel.exprDepth h1,
         checkMetric_mono rel.compoundSelect h2,
         checkMetric_mono rel.functionArg h3,
         checkMetric_mono rel.joinTableCap h4,
         checkMetric_mono rel.variableNumber h5,
         checkMetric_mono rel.column h6,
         checkMetric_mono rel.column h7,
         checkMetric_mono rel.column h8,
         checkMetric_mono rel.column h9,
         checkMetric_mono rel.column h10⟩

/-- Coercion: a bounded fragment under a stricter profile lifts to
    any wider profile. -/
def BoundedFragment.relax {stricter wider : LimitProfile}
    (rel : wider.Relaxes stricter) (bf : BoundedFragment stricter) :
    BoundedFragment wider :=
  ⟨bf.val, bf.property.mono rel⟩

/-- Merge preserves `WithinLimits`: if both parts are within a profile,
    their merge is too. -/
theorem WithinLimits.merge {a b : FragmentMetrics} {p : LimitProfile}
    (ha : WithinLimits a p) (hb : WithinLimits b p) :
    WithinLimits (a.merge b) p := by
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10⟩ := ha
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7, hb8, hb9, hb10⟩ := hb
  exact ⟨mergeOpt_within ha1 hb1, mergeOpt_within ha2 hb2,
         mergeOpt_within ha3 hb3, mergeOpt_within ha4 hb4,
         mergeOpt_within ha5 hb5, mergeOpt_within ha6 hb6,
         mergeOpt_within ha7 hb7, mergeOpt_within ha8 hb8,
         mergeOpt_within ha9 hb9, mergeOpt_within ha10 hb10⟩
where
  mergeOpt_within {a b : Option Nat} {bound : Nat}
      (ha : checkMetric a bound = true) (hb : checkMetric b bound = true) :
      checkMetric (FragmentMetrics.merge.mergeOpt a b) bound = true := by
    cases a with
    | none => exact hb
    | some na =>
      cases b with
      | none => exact ha
      | some nb =>
        simp [FragmentMetrics.merge.mergeOpt, checkMetric] at ha hb ⊢
        exact Nat.max_le.mpr ⟨ha, hb⟩

/-- `WithinLimits` is decidable. -/
instance (m : FragmentMetrics) (p : LimitProfile) : Decidable (WithinLimits m p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- A structural rename/embedding that preserves each metric field
    preserves `WithinLimits`. -/
theorem WithinLimits.of_le_metrics {m₁ m₂ : FragmentMetrics} {p : LimitProfile}
    (h : WithinLimits m₂ p)
    (h_expr : ∀ (n : Nat), m₁.exprHeight = some n → ∃ (k : Nat), m₂.exprHeight = some k ∧ n ≤ k)
    (h_comp : ∀ (n : Nat), m₁.compoundSelectTerms = some n → ∃ (k : Nat), m₂.compoundSelectTerms = some k ∧ n ≤ k)
    (h_arity : ∀ (n : Nat), m₁.maxFunctionArity = some n → ∃ (k : Nat), m₂.maxFunctionArity = some k ∧ n ≤ k)
    (h_join : ∀ (n : Nat), m₁.joinSources = some n → ∃ (k : Nat), m₂.joinSources = some k ∧ n ≤ k)
    (h_param : ∀ (n : Nat), m₁.maxHostParamIndex = some n → ∃ (k : Nat), m₂.maxHostParamIndex = some k ∧ n ≤ k)
    (h_proj : ∀ (n : Nat), m₁.projectionWidth = some n → ∃ (k : Nat), m₂.projectionWidth = some k ∧ n ≤ k)
    (h_group : ∀ (n : Nat), m₁.groupByCount = some n → ∃ (k : Nat), m₂.groupByCount = some k ∧ n ≤ k)
    (h_order : ∀ (n : Nat), m₁.orderByCount = some n → ∃ (k : Nat), m₂.orderByCount = some k ∧ n ≤ k)
    (h_ins : ∀ (n : Nat), m₁.insertValueCount = some n → ∃ (k : Nat), m₂.insertValueCount = some k ∧ n ≤ k)
    (h_upd : ∀ (n : Nat), m₁.updateSetCount = some n → ∃ (k : Nat), m₂.updateSetCount = some k ∧ n ≤ k) :
    WithinLimits m₁ p := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨le_of_bound h1 h_expr, le_of_bound h2 h_comp,
         le_of_bound h3 h_arity, le_of_bound h4 h_join,
         le_of_bound h5 h_param, le_of_bound h6 h_proj,
         le_of_bound h7 h_group, le_of_bound h8 h_order,
         le_of_bound h9 h_ins, le_of_bound h10 h_upd⟩
where
  le_of_bound {m₁ m₂ : Option Nat} {bound : Nat}
      (h : checkMetric m₂ bound = true)
      (hle : ∀ (n : Nat), m₁ = some n → ∃ (k : Nat), m₂ = some k ∧ n ≤ k) :
      checkMetric m₁ bound = true := by
    cases hm : m₁ with
    | none => simp [checkMetric]
    | some n =>
      obtain ⟨k, hk, hnk⟩ := hle n hm
      rw [hk] at h
      simp [checkMetric] at h ⊢
      exact Nat.le_trans hnk h

end Silmaril.SQLite.Limits
