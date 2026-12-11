module

public import Silmaril.Semantics.Domain.ScottInduction

/-! # Isabelle/LCF's coalesced sum of pointed ω-cpos -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

open OmegaCompletePartialOrder Silmaril.Semantics.Domain

variable (A B : DomainCat.{0})

/-- The two axes of a product meet in their common bottom. -/
def axes : Set (A × B) := {p | p.1 = ⊥ ∨ p.2 = ⊥}

theorem axes_closed : ChainClosed (axes A B) :=
  (ChainClosed.eq_of_continuous Prod.ωScottContinuous_fst ωScottContinuous.const).union
    (ChainClosed.eq_of_continuous Prod.ωScottContinuous_snd ωScottContinuous.const)

abbrev StrictSum := ↥(axes A B)

instance : OmegaCompletePartialOrder (StrictSum A B) := (axes_closed A B).omegaCompletePartialOrder
instance : OrderBot (StrictSum A B) where
  bot := ⟨(⊥, ⊥), Or.inl rfl⟩
  bot_le _ := ⟨bot_le, bot_le⟩

variable {A B} {C : DomainCat.{0}}

def inl (x : A) : StrictSum A B := ⟨(x, ⊥), Or.inr rfl⟩
def inr (y : B) : StrictSum A B := ⟨(⊥, y), Or.inl rfl⟩

abbrev WhenInput (A B C : DomainCat.{0}) := (A →𝒄 C) × (B →𝒄 C) × StrictSum A B

open Classical in
/-- The handlers need not be strict. Neither is invoked on the common bottom. -/
noncomputable def whenFun (p : WhenInput A B C) : C :=
  if p.2.2.val.1 ≠ ⊥ then p.1 p.2.2.val.1
  else if p.2.2.val.2 ≠ ⊥ then p.2.1 p.2.2.val.2
  else ⊥

end Silmaril.Logic.Isabelle.Logics.LCF
