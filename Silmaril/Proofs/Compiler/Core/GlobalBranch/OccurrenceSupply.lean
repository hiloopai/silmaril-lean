module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence.Defs

public section

namespace Proofs.Compiler.Core.GlobalBranch.OccurrenceSupply

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence

theorem code_injective : Function.Injective pathCode := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q <;> simp_all [pathCode]
  | cons x xs ih =>
    intro q h
    cases q with
    | nil => simp [pathCode] at h
    | cons y ys =>
      simp only [pathCode, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      exact congrArg₂ List.cons h.1 (ih h.2)

end Proofs.Compiler.Core.GlobalBranch.OccurrenceSupply
