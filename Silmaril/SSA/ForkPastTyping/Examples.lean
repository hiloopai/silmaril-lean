module

public import Silmaril.SSA.ForkPastTyping.Thms

/-! Closed clients for Neel Krishnaswami's original standard threaded SSA.
See the [notice](../../../NOTICES/KrishnaswamiSSA/README.md)
and [guide](../../../docs/ssa/ssa-v2/comparisons/fork-past-typing.md). -/

public section

namespace SSA.ForkPastTyping.Examples

open Ref SSA.Std
open scoped ProdAlg

local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)

/-- A closed instance with the actual schema and a total source. -/
theorem total_counterexample :
    CLaw (eff ℕ) (ax ℕ) D true (apart []) (early []) (late []) .emp ∧
    D (.reg .tot (apart []) (early []) .emp Fx.nbOnly) ∧
    ∀ μ ε, ¬ D (.reg μ (apart []) (late []) .emp ε) :=
  ⟨schema [], early_total [], late_untypable (Γ := []) ()⟩

/-- S7 asks only for partial safety, allowing any grade on the other side. -/
theorem partial_counterexample :
    CLaw (eff ℕ) (ax ℕ) D true (apart []) (early []) (late []) .emp ∧
    D (.reg .part (apart []) (early []) .emp Fx.nbOnly) ∧
    ¬ ∃ ε, D (.reg .part (apart []) (late []) .emp ε) :=
  ⟨total_counterexample.1, .forgetReg total_counterexample.2.1,
    fun ⟨ε, h⟩ => total_counterexample.2.2 .part ε h⟩

end SSA.ForkPastTyping.Examples
