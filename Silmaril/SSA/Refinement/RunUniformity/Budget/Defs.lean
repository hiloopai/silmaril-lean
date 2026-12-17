module

public import Mathlib.Data.Finset.Card
public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/-!
# Finite delay bounds for infinitely marked runs

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6, refinement §4.14
and ghost code, “`fix-unif` and `fix-sim` on the order on runs”, revision
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Sys.MarkBudget

variable {Z : Type*}

/-- At most `k` arbitrary transitions, then a required marked move.
A transition in the waiting period can itself carry a mark. -/
inductive Gap (U : Sys Z) : ℕ → Z → Z → Prop
  | mark {k s t} : U.move s true t → Gap U k s t
  | wait {k s t u} : U.tr s t → Gap U k t u → Gap U (k + 1) s u

/-- A finite witness with `n` required marks. The first uses entry
`i` of the budget and each successive mark uses the next entry. -/
def Prefix (U : Sys Z) (b : ℕ → ℕ) (i : ℕ) : ℕ → Z → Prop
  | 0, _ => True
  | n + 1, s => ∃ t, Gap U (b i) s t ∧ Prefix U b (i + 1) n t

/-- The finite witnesses may disagree completely. Only the delay
bounds have to be chosen before the length of the finite test. -/
def Bounded (U : Sys Z) (s : Z) : Prop :=
  ∃ b : ℕ → ℕ, ∀ n, Prefix U b 0 n s

/-- Local finite branching up to a step-for-step simulation. Every
representative used in the proof must itself be a legal successor. -/
def FiniteReps (U : Sys Z) (edge : Z → Prop) : Prop :=
  ∃ F : Finset Z, ∀ t, edge t → ∃ v ∈ F, edge v ∧ ∃ R, U.Sim U R ∧ R t v

end SSA.Sys.MarkBudget
