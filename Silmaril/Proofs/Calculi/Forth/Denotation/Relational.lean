module

public import Silmaril.Calculi.Forth.Denotation.Relational.Defs
public import Silmaril.Calculi.Forth.Effects.Thms

/-! # Finite powerset iteration and independent transition derivations -/

public section
namespace Silmaril.Calculi.Forth.Denotation.Proofs

open Effects Elgot
open scoped Elgot.Nondet

variable {A N P W : Type} (rules : Rules A N P) (spec : PrimSpec A P W)

private theorem mem_step (c : Config A N P W) (r : Result A N P W) :
    r ∈ₘ stepM rules (relational spec) c ↔ Step rules spec c r :=
  (stepM_iff support (relational spec)).symm

theorem mem_denote (c : Config A N P W) (o : Reply A W) :
    o ∈ₘ denote rules (relational spec) c ↔ Exec rules spec c o := by
  rw [denote, Nondet.mem_iter_iff]
  constructor
  · intro run
    induction run with
    | done h => exact ⟨1, .halt ((mem_step rules spec _ _).mp h)⟩
    | more h _ ih =>
      obtain ⟨n, hs⟩ := ih
      exact ⟨n + 1, .step ((mem_step rules spec _ _).mp h) hs⟩
  · rintro ⟨n, run⟩
    generalize eq : Sum.inl o = r at run
    induction run with
    | zero => cases eq
    | halt h => exact .done ((mem_step rules spec _ _).mpr (eq.symm ▸ h))
    | step h _ ih => exact .more ((mem_step rules spec _ _).mpr h) (ih eq)

end Silmaril.Calculi.Forth.Denotation.Proofs
