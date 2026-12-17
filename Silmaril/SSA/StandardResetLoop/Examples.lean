module

public import Silmaril.SSA.StandardResetLoop.Thms

/-! Named clients of the base §4.9 separation for Neel Krishnaswami's standard heap. -/

public section
namespace SSA.StandardResetLoop.Examples
open StandardReset Ref Silmaril.SSA.FixIgnores

/-- Even fixing the handler, supplying both original typings, and
requiring semantic equality cannot make the rule admissible. -/
theorem no_rule : ¬ (∀ (P Q : Assn I (U :: ctx)) (t : RTm I ctx (.prod L L) (.lab L)),
    Silmaril.SSA.FixIgnores.Precise Q →
    Der (Std.specs ℕ) E (.lab .part ((inv P Q).prod (inv P Q)) t (inv P Q)) →
    Der sg E (.eqLab ((inv P Q).prod (inv P Q)) (onBack Q t) (hv Q (onBack Q t)) (inv P Q)) →
    Der sg E (.lab .part (inv P Q) (.fix .stoup t) (inv P Q)) →
    Der sg E (.lab .part (inv P Q) (hv Q (.fix .stoup t)) (inv P Q)) →
    EqLab (inv P Q) (.fix .stoup t) (hv Q (.fix .stoup t)) (inv P Q) →
    Der sg E (.eqLab (inv P Q) (.fix .stoup t) (hv Q (.fix .stoup t)) (inv P Q))) :=
  fun rule => not_derived header (rule held wide body StandardResetLoop.precise rounds.1
    premise endpoints.1 endpoints.2 agreement.1)

/-- Agreement in the earlier test does not imply derivability. -/
theorem earlier_test :
    StandardReset.Test (.eqLab header loop (hv wide loop) header) ∧
    ¬ Der sg E (.eqLab header loop (hv wide loop) header) :=
  ⟨agreement.2,not_derived header⟩

/-- Semantic determinism of this totally typed round cannot supply
the syntactic annotation needed by direct simulation. -/
theorem deterministic_gap :
    Der sg E (.lab .tot exits body header) ∧
    ValidLab .part (exits.set Fx.one) body (header.set Fx.one) ∧
    ¬ Der sg E (.lab .part (exits.set Fx.one) body (header.set Fx.detNb)) :=
  ⟨total_round,semantic_effects,no_effect (φ := Fx.detNb) (π := .det) trivial _⟩

/-- Even the broad reset is nominally pure here. -/
theorem broad_identity : AgreeLab (entry wide) .stoup header :=
  reset_identity StandardResetLoop.precise singleton

end SSA.StandardResetLoop.Examples
