module

public import Silmaril.Computability.Halting.Examples.Defs
public import Silmaril.Computability.Halting.Thms

@[expose] public section

namespace Silmaril.Proofs.Computability.Halting.Examples

open Silmaril.Computability.Halting (code_haltsWithin_iff urm_halts_iff)
open Silmaril.Computability.Halting.Examples
open Silmaril.Logic.Halting.Catalogue
open Cslib (SKI)
open Cslib.URM (State Step)
open scoped Cslib.SKI

theorem skiZero_trace :
    Relation.RelatesInSteps SKI.Red (Silmaril.Computability.Halting.codeToSKI .zero 0) .K 3 := by
  change Relation.RelatesInSteps SKI.Red
    (SKI.K ⬝ SKI.Zero ⬝ SKI.Zero ⬝ SKI.I ⬝ SKI.K) .K 3
  exact .tail _ _ _ 2
    (.tail _ _ _ 1
      (.tail _ _ _ 0 (.refl _) (.red_head _ _ _ (.red_head _ _ _ (.red_K _ _))))
      (.red_head _ _ _ (.red_K _ _)))
    (.red_I _)

theorem loop_nonhalting : ¬ loop.Halts := by
  intro h
  obtain ⟨final, steps, halted⟩ := (urm_halts_iff [.J 0 0 0] []).mp h
  have self : Step [.J 0 0 0] (State.init []) (State.init []) := .jump_eq rfl rfl
  have same : final = State.init [] := by
    clear halted
    induction steps with
    | refl => rfl
    | tail _ step ih =>
        rw [ih] at step
        exact Step.deterministic step self
  subst final
  exact Nat.not_succ_le_zero 0 halted

theorem twoSuccessors_miss : ¬ twoSuccessors.HaltsWithin 1 := by
  rw [show twoSuccessors = Silmaril.Computability.Halting.codePoint (.comp .succ .succ) 0 from rfl,
    code_haltsWithin_iff]
  simp [Nat.Partrec.Code.evaln.eq_7, Nat.Partrec.Code.evaln.eq_3]

theorem zeroBound_sound (n : Nat) (h : codeZero.HaltsWithin n) :
    skiZero.HaltsWithin (n + 2) := by
  obtain ⟨_, hw⟩ := (code_haltsWithin_iff .zero 0 n).mp h
  have positive := Nat.Partrec.Code.evaln_bound (Option.mem_def.mpr hw)
  have within : 3 ≤ n + 2 := by omega
  exact ⟨⟨(.K, 3), ⟨skiZero_trace, trivial⟩, within⟩⟩

end Silmaril.Proofs.Computability.Halting.Examples
