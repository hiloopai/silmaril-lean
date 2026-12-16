module

public import Silmaril.SSA.ExecutionComparison.Approximation.Thms
public import Silmaril.SSA.ExecutionComparison.Choice.Thms
public import Silmaril.SSA.ExecutionComparison.Exchange.Thms
public import Silmaril.SSA.ExecutionComparison.Inhale.Thms
public import Silmaril.SSA.ExecutionComparison.Witness.Thms

/-! Public clients of the comparisons with Neel Krishnaswami's ssa-v2. -/

namespace SSA.ExecutionComparison

open Nom Machine

example : Choice.pred ⟨3⟩ = .inr ⟨2⟩ ∧ Choice.pred ⟨0⟩ = .inl () := ⟨rfl, rfl⟩

example : Tree.dagger Choice.down ⟨3⟩ = Tree.ret () := Choice.countdown _

example (w : Choice.W) :
    Choice.M.out (Tree.dagger Choice.coin ()) w ≠
      Choice.M.out ((Choice.choose ()).bind (Tree.dagger Choice.down)) w :=
  Choice.lost_divergence w

example (w : Inhale.W) :
    Inhale.old.out (Inhale.temp.bind Inhale.reveal) w ≠ Inhale.old.out (Inhale.reveal .tick) w :=
  Inhale.observable w

example : Witness.isZero (.num 0) = true ∧ Witness.isZero (.num 1) = false := ⟨rfl, rfl⟩

example : ¬ ∃ b, Witness.M.Agree (Witness.read 3) (Witness.leaf b) (⋃ n, Witness.cell 3 n) :=
  Witness.no_existential_leaf 3

open Exchange in
example : LocalOutcomes.I9 shared ∧ Ref.EqReg exits before after inputs ∧
    ¬ Ref.Der shared grades (.eqReg exits before after inputs) :=
  ⟨exactFrame, holds, underivable⟩

open OmegaCompletePartialOrder Approximation in
example (C : Chain (Tree Choice.S.R Unit)) (D : Finset ℕ)
    (hs : ∀ i, Supports (↑D : Set ℕ) (C i)) (w : Choice.W) (n : ℕ)
    (he : Choice.M.Equivariant) (hi : Choice.M.NoInvent)
    (fault : Finite Choice.M (fun a v => Choice.M.step a v = none) (ωSup C) w n none) :
    ∃ i, Finite Choice.M (fun a v => Choice.M.step a v = none) (C i) w n none :=
  chain he hi he.fault hs fault

end SSA.ExecutionComparison
