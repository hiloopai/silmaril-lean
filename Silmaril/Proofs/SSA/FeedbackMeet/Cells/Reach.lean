module

public import Silmaril.SSA.FeedbackMeet.Cells.Defs
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Square
import Silmaril.Proofs.SSA.FeedbackMeet.Cells.Types
import Silmaril.SSA.FeedbackMeet.Thms
import Silmaril.SSA.BaseStructure.Standard.Thms

/-! # Which inputs need a second round?

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cells.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
local notation "D" => Der (specs ℕ) (effects ℕ)

open RecordSaturation SepAlg BaseRecordEquality

private noncomputable abbrev last := bank .bot .bot .top

private theorem last_in : Inside last second := by
  intro γ x
  rcases x with (x | y) | z
  · exact fun _ h => h.elim
  · exact fun _ h => h
  · exact fun _ h => h

private theorem separate : Covered first last :=
  ⟨⟨cover_of_comparable fun _ => .inl (fun _ h => h.elim),
    cover_of_comparable fun _ => .inl (fun _ h => h.elim)⟩,
    cover_of_comparable fun _ => .inr (fun _ h => h.elim)⟩

private theorem step : D (.lab .part (exits.prod ((first.meet last).set .none)) body (both.set .none)) := by
  have a := (adds ((admits 0).or (admits 1))).forgetLab.thenLab .none
  simp only [BaseStructure.Standard.seq_none] at a
  have f : D (.lab .part (.arr Loc ((admits 0).or .bot) .none) grow
      (.arr Loc ((admits 0).or (admits 1)) .none)) :=
    a.narrowLab (.arr (fun _ _ h => .inl h) (Fx.le_refl _))
  have b : D (.lab .part exits toss (.arr Bit (Assn.top.or .bot) .none)) :=
    coin.forgetLab.subLab (.arr (fun _ _ _ => trivial) (Fx.le_none _))
  exact .pair (.pair (.sletLab (.fst (.fst (.snd .stoup))) f) (.sletLab (.fst .stoup) b))
    (.snd (.snd .stoup))

theorem reached : Reach (specs ℕ) (effects ℕ) exits body both first second both := by
  have p : Reach (specs ℕ) (effects ℕ) exits body both first second first := .left (.left _ _)
  have q : Reach (specs ℕ) (effects ℕ) exits body both first second second := .right (.right _ _)
  have l : Inside last both := fun γ x _ h => q.inside γ x (last_in γ x h)
  have u : Inside last (close second) := by
    intro γ x w h
    rw [LTyR.at_star]
    exact ⟨w, emp, last_in γ x h, trivial, join_emp w⟩
  exact .next (.cover p (.frame q l u) separate) (fun _ _ _ h => h) step

theorem joined : BaseRuleRepair.TypedEquation (specs ℕ) (effects ℕ) exits loop shifted both :=
  mixed .stoup grades₀ grades₁ square reached

end SSA.FeedbackMeet.Cells.Proofs
