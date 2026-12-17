module

public import Silmaril.SSA.StandardResetLoop.Observation.Defs

/-! The test compares both finite marked exits and possible sustained
progress at every input allowed by Neel Krishnaswami's framed assertions. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop

open StandardReset Ref Nom SepAlg
variable {X : Type} [Nominal ℕ X]

abbrev Fixes (π : FinPerm ℕ) (D : Finset ℕ) := ∀ n ∈ D, π n = n

/-- Permutations fixing D preserve the postcondition. -/
def Stable (D : Finset ℕ) (P : Bool → X → W → Prop) :=
  ∀ π, Fixes π D → ∀ j x v, P j x v → P j (π • x) (π • v)

/-- Equality of both tests at a single whole heap. -/
def Matches (c d : I.T X) (w : W) : Prop :=
  (Productive c w ↔ Productive d w) ∧
  ∀ i D P, Stable D P → (May true c w i P ↔ May true d w i P)

/-- Include all compatible heap frames. -/
def Same (c d : I.T X) (P : Set W) : Prop :=
  ∀ a ∈ P, ∀ g w, Join a g w → Matches c d w

/-- An effect annotation excludes sustained progress. Switching off
observation preserves all finite tests, including the bit. -/
def Quiet (c : I.T X) (w : W) : Prop :=
  ¬ Productive c w ∧ ∀ i D P, Stable D P → (May true c w i P ↔ May false c w i P)

def Good (c : I.T X) (P : Set W) : Prop :=
  ∀ a ∈ P, ∀ g w, Join a g w → Quiet c w

/-- The invariant for all four sorts of judgment. -/
def Test (j : Judg I E) : Prop :=
  match j with
  | .reg _ _ r P ε => ∀ γ p, (E.fx ε).has p → Good (r.den γ) (P.sat γ)
  | .lab _ _ t M => ∀ γ x p, (M.fx x).has p → Good (t.den γ x) (M.at γ x)
  | .eqReg _ r s P => ∀ γ, Same (r.den γ) (s.den γ) (P.sat γ)
  | .eqLab _ t u M => ∀ γ x, Same (t.den γ x) (u.den γ x) (M.at γ x)

end SSA.StandardResetLoop
