module

public import Silmaril.Logic.Lem.Indreln.Defs
public import Silmaril.Semantics.SOS.Defs

/-! # Ground instances of positive Lem rules

After evaluating the tests, keep a list of the recursive calls needed
as subderivations. Conjunction concatenates lists. Disjunction lets a
derivation use either branch.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln

open Core Silmaril.Semantics

variable {T : TypeModel} {F : Fragment} {n m d : Nat} {σ : Signature n m} {Γ : Ctx n d}
  (M : Model F) (δ : TyEnv n)

def Premise.supports (ρ : Env δ Γ) : Premise F σ Γ → List (Fact T σ δ) → Prop
  | .test t, js => t.eval M δ ρ = true ∧ js = []
  | .call a, js => js = [a.fact M δ ρ]
  | .both p q, js => ∃ ls rs, p.supports ρ ls ∧ q.supports ρ rs ∧ js = ls ++ rs
  | .either p q, js => p.supports ρ js ∨ q.supports ρ js

/-- Grounding uses only the syntax and the model of earlier symbols. -/
def Block.ground (B : Block F σ) : Set (SOS.Rule (Fact T σ δ)) :=
  {g | ∃ r ∈ B.rules, ∃ ρ, r.premise.supports M δ ρ g.premises ∧ r.head.fact M δ ρ = g.conclusion}

end Silmaril.Logic.Lem.Indreln
