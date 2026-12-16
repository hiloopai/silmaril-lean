module

public import Silmaril.SSA.AssertionSigma.Settings.Thms
public import Silmaril.SSA.AssertionSigma.Reachability.Thms

/-! # Boolean fibres and a family of effective loops (*SSA v2*, `lab-sigma.md` §§2, 7) -/

@[expose] public section

namespace Silmaril.SSA.AssertionSigma

/-- In the target Boolean fibre, U tells where falsity is observable. -/
def fibre {H : Type*} (U : Set H) (h : H) : Set Bool := {b | b = true ∨ h ∈ U}

/-- Test the bounded evaluator and either exit or increase the bound. -/
def searchStep (c : Nat.Partrec.Code) (n : ℕ) : Unit ⊕ ℕ :=
  cond (Nat.Partrec.Code.evaln n c 0).isSome (.inl ()) (.inr (n + 1))

/-- Finite exits of a deterministic search. -/
def search (c : Nat.Partrec.Code) : ℕ → Set Unit := runs (fun n => {searchStep c n})

end Silmaril.SSA.AssertionSigma
