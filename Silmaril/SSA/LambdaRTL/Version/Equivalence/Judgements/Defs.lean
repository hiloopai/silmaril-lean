module

public import Silmaril.SSA.LambdaRTL.Version.Institution.Defs
public import Silmaril.SSA.LambdaRTL.RoundTrip.Thms
public import Silmaril.SSA.LambdaRTL.Quotient.Defs

/-! Lowering open judgements over the expanded register alphabet. Use one renaming for
both sides to preserve their correlations under universal quantification over stores. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements

open Silmaril.SSA.LambdaRTL.Institution

variable {V L F : Type} [DecidableEq V]

def support (j : SSAJudgement (V × ℕ) L F) : Finset (V × ℕ) :=
  j.lhs.vars ∪ j.rhs.vars ∪ j.ctx

noncomputable def lower [Infinite V] (j : SSAJudgement (V × ℕ) L F) : Judgement V L F :=
  let f := RoundTrip.deversion (support j)
  ⟨j.ctx.image f, j.lhs.rename f, j.rhs.rename f⟩

end Silmaril.SSA.LambdaRTL.Version.Equivalence.Judgements
