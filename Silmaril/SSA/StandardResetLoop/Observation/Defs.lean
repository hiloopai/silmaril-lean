module

public import Silmaril.SSA.StandardResetLoop.Defs

/-!
# A productive-path test for the base label calculus

New Silmaril observation on **Neel Krishnaswami**'s original trees.
It is used to test derivations, independently of nominal validity.
-/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop
open StandardReset Ref Nom SepAlg

/-- A spread unit inhale whose family admits a cell containing 2.
The test examines the entire assertion, including incompatible alternatives. -/
def Banned (a : A) : Prop :=
  Mark a ∧ ∃ F, a = inh U F ∧ ∃ w ∈ F.sat .unit, ∃ p, w.val p = some (.num 2)

/-- Angelic choice of a nominal step, with its private names fresh
for any prescribed finite set. -/
def Move (a : A) (w : W) (P : I.sig.R a → W → Prop) : Prop :=
  ∀ D : Finset ℕ, ∃ B y v O, I.M.step a w = some O ∧ Nom.Res.mk B (y, v) ∈ O ∧
    B ⊆ supp (y, v) ∧ Disjoint B D ∧ P y v

/-- With observation disabled, accept every step and leave the bit alone. -/
abbrev ban : Bool → A → Prop
  | true => Banned
  | false => fun _ => False

abbrev flag : Bool → A → Bool → Bool
  | true => next
  | false => fun _ i => i

variable {X : Type}

/-- Reach a predicate of the residual tree without a banned step.
The boolean remembers any spread inhale encountered since the last cut. -/
inductive Scan (watch : Bool) (P : Bool → I.T X → W → Prop) : Bool → I.T X → W → Prop
  | now {i c w} (hit : P i c w) : Scan watch P i c w
  | node {i a k w R} (ok : ¬ ban watch a) (step : Move a w R)
      (more : ∀ y v, R y v → Scan watch P (flag watch a i) (k y) v) : Scan watch P i (.node a k) w

/-- Finite observations require a return. -/
def May (watch : Bool) (c : I.T X) (w : W) (i : Bool) (P : Bool → X → W → Prop) : Prop :=
  Scan watch (fun j t u => ∃ x, t = Tree.ret x ∧ P j x u) i c w

/-- A greatest fixed point. Each renewal must see a new mark.
Bottom, a silent cycle, and arbitrarily long separate finite runs do
not by themselves satisfy the test. -/
def Productive (c : I.T X) (w : W) : Prop :=
  ∃ R : I.T X → W → Prop, R c w ∧ ∀ d v, R d v →
    Scan true (fun i e u => i = true ∧ R e u) false d v

end SSA.StandardResetLoop
