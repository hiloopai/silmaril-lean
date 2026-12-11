module

public import Silmaril.Logic.Isabelle.Logics.FOL.Coding.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Coding

open Silmaril.Logic.Isabelle.Logics.FOL

theorem termCode_injective {k} : Function.Injective (@termCode k) := by
  intro a
  induction a with
  | var i =>
    intro b h
    cases b <;> simp [termCode, Nat.pair_eq_pair] at h
    exact congrArg _ (Fin.ext h)
  | @app n o ts ih =>
    intro b h
    cases b with
    | var => simp [termCode, Nat.pair_eq_pair] at h
    | @app m f us =>
      simp only [termCode, Nat.pair_eq_pair, Nat.add_right_cancel_iff, Encodable.encode_inj] at h
      obtain ⟨rfl, rfl, he⟩ := h
      exact congrArg _ (funext fun i => ih i (congrFun (List.ofFn_injective he) i))

theorem formulaCode_injective {k} : Function.Injective (@Formula.code k) := by
  intro a
  induction a <;> intro b h <;> cases b <;>
    simp only [Formula.code, Nat.pair_eq_pair, Nat.reduceEqDiff, false_and, true_and,
      termCode_injective.eq_iff] at h
  all_goals grind

theorem seqCode_injective : Function.Injective Seq.code := by
  rintro ⟨k, Γ, P⟩ ⟨m, Δ, Q⟩ h
  simp only [Seq.code, Nat.pair_eq_pair, Encodable.encode_inj] at h
  obtain ⟨rfl, hctx, hgoal⟩ := h
  rw [formulaCode_injective hgoal, formulaCode_injective.list_map hctx]

end Silmaril.Proofs.Logic.Isabelle.Logics.FOL.Coding
