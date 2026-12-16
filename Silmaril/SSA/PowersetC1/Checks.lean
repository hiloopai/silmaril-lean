module

public import Silmaril.SSA.PowersetC1.Thms

/-! Public clients for Neel Krishnaswami's historical powerset C1. -/

@[expose] public section

namespace Silmaril.SSA.PowersetC1.Example

open _root_.SSA SSA.SepAlg AssertionPowerset HeapTheory PowersetC1.Finite

/-- Countably infinite locations, one cell value, no pure primitives. -/
abbrev data : Data where
  Base := Bool
  loc := false
  val := true
  base
    | false => ℕ
    | true => Unit
  POp := Empty
  src := Empty.elim
  trg := Empty.elim
  pop p := p.elim

variable (c : Call data)

example : (spec data (fun _ => ret (.inl ()))).Valid := valid_left data

example (h : (spec data c).Valid) :
    (spec data c).Equivalent (forward data) (constant data)
      (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  equivalent data c h

example : GuardProof (spec data c) (forward data) (constant data) (fun _ _ => {emp}) :=
  guardProof data c

example :
    ¬ Proof (spec data c) (fromSchemas (spec data c) (uniform data c)) (I := Unit)
      (forward data) (constant data) (fun _ _ _ => {emp}) (fun _ _ _ => {emp}) :=
  (counterexample data c (0, ())).2.2.2

/-- The obstruction survives restricting the precondition to a single
data input. There is no need to compare infinitely many proof trees. -/
example (l : ℕ) :
    ¬ Proof (spec data c) (fromSchemas (spec data c) (uniform data c)) (I := Unit)
      (forward data) (constant data) (fun _ γ _ => {h | γ.2.1 = l ∧ h = emp})
      (fun _ _ _ => {emp}) := by
  apply not_finite data c (l, ()) () (fun _ _ _ _ h => h)
  exact ⟨rfl, rfl⟩

/-- Enabling the separate §5.4 rule in the pointwise calculus proves
the equation. It is excluded from C1. -/
example (h : (spec data c).Valid) :
    (spec data c).Proves (uniform data c) true (forward data) (constant data)
      (fun _ _ => {emp}) (fun _ _ => {emp}) :=
  (Spec.proves_test_iff h (models_uniform data c)).mpr
    ⟨(typed data c).1, (typed data c).2, equivalent data c h⟩

end Silmaril.SSA.PowersetC1.Example
