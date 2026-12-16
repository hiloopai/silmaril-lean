module

public import Silmaril.SSA.ContextHoles.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# A typed context with a hidden choice of frame

New counterexample for Neel Krishnaswami's *ssa-v2*, (P4)/(T3).
See `NOTICES/KrishnaswamiSSA` and the concurrent comparison in
`docs/ssa/ssa-v2/comparisons/contexts.md`.
-/

@[expose] public section

namespace SSA.ContextsComparison

open Nom Ref SepAlg SSA.Std
open scoped ProdAlg

noncomputable section

abbrev T := thr ℤ
abbrev Γ : Ctx sig := [.base .loc]
abbrev Δ : Ctx sig := .unit :: Γ
abbrev L (Ξ : Ctx sig) : LTyR T.parts Ξ (.arr .unit) := .arr .unit .top Fx.one

/-- The context starts with the usual obligation token and nothing else. -/
abbrev initial : CAssn T Γ := Ref.obsA T Γ ⊤ ∅

/-- The address is known in the environment. The unit response reveals no contents. -/
def cell (n : ℕ) : Assn (model ℤ) Δ := pt (.var (.s .z)) (numT n)

/-- The caller retains the token in the zero case and passes it in the one case. -/
def pre : CAssn T Δ :=
  (liftA T (cell 0)).or ((liftA T (cell 1)).star initial.wk)

/-- Inhale one of the two cells and call the hole with the same environment in either case. -/
def context : CCtx T Δ (.arr .unit) Γ (.arr .unit) .reg :=
  .inhale .unit ((cell 0).or (cell 1)) .hole

/-- Two syntactic substitutions with the same partial typing. -/
abbrev finish := CTm.retUnit T Δ
def repeatForever : CTm T Δ (.arr .unit) .reg := .app (.fix .stoup (.snd .stoup)) .unit

abbrev arg : (model ℤ).env Γ := ((), (1 : ℤ))
abbrev Fill := Pool.Fill ℤ (model ℤ).sig T.Fml (regHoles (model ℤ) Δ (.arr .unit))

end

end SSA.ContextsComparison
