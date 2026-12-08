module

public import Silmaril.Semantics.SQLite.Limits.Metrics.Defs
import Silmaril.Proofs.Semantics.SQLite.Limits.Metrics

/-!
# Limit Profile Theorems

Monotonicity of `WithinLimits` under `Relaxes`, structural preservation
under embeddings, and decidability/reflection properties.
-/

@[expose] public section

namespace Silmaril.SQLite.Limits

/-- **Monotonicity**: if metrics are within a stricter profile and
    the wider profile relaxes it, the metrics are within the wider
    profile. This is the key property for limit subsumption. -/
theorem WithinLimits.mono {m : FragmentMetrics} {stricter wider : LimitProfile}
    (h : WithinLimits m stricter) (rel : wider.Relaxes stricter) :
    WithinLimits m wider :=
  Proofs.WithinLimits.mono h rel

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
    WithinLimits (a.merge b) p :=
  Proofs.WithinLimits.merge ha hb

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
    WithinLimits m₁ p :=
  Proofs.WithinLimits.of_le_metrics h h_expr h_comp h_arity h_join h_param
    h_proj h_group h_order h_ins h_upd

end Silmaril.SQLite.Limits
