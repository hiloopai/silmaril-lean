module

public import Silmaril.SSA.AcquireChoice.Thms

/-!
# One input and both deliveries of the mixed lock invariant

Client for the independent proof of **Neel Krishnaswami**’s *ssa-v2*,
`notes/concurrent/total-runs.md` §10.2 X5(c) at
`aa55df56b101537cecd84b3411535fad12ca07fb`. See `NOTICES/KrishnaswamiSSA`
and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

public section

namespace SSA.Pool.AcquireChoice.Client

open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section

/-- Root 2 owns exactly the same resource in both tests, even at a common reservation. -/
theorem initialized (D : Finset ℕ) :
    ∃ U, D ⊆ U ∧ ∀ b, Start (Observer (frame 1 0 b)) U (table 1 0 b) 2 (start 1 0) none .unit ∧
      FitsAt sem (pool 1 0 2 b (subject 1 0)) (frame 1 0 b) (whole 1 0 b) := by
  obtain ⟨U, sub, st⟩ := both_starts 1 0 2 D
  exact ⟨U, sub, fun b => ⟨st b, fits (by decide) b _⟩⟩

theorem take_outer (b : Bool) :
    Step machine sem (pool 1 0 2 b (subject 1 0)) (frame 1 0 b) 2 ∅ {0}
      (Cfg.one ((table 1 0 b).lkIns 1 (gate 0, .held)) 2 (rest 1 0) (held 1 0 b) none) :=
  delivery (by decide) b

theorem distinct : held 1 0 false ≠ held 1 0 true :=
  held_ne (by decide)

theorem continuation (b : Bool) :
    middle 1 0 b ∈ after.sat (env 1 0) ∧
      pointwise.safe (returns 1 0) {1, 0} (rest 1 0) (middle 1 0 b) :=
  ⟨(after_iff (by decide) _).mpr ⟨b, rfl⟩, rest_lifted (by decide) (by simp) (by simp) b⟩

theorem no_witness (D : Finset ℕ) (m : WithTop ℕ) :
    ¬ SC.Pool.TotBelow machine sem lvl (post 1 0) D (subject 1 0) (start 1 0) m ∅ :=
  not_below (by decide) D m

theorem typed_separation :
    (Ref.scTotCl threads).safe (returns 1 0) {1, 0} (program.den (env 1 0)) (initial 1 0) ∧
      ¬ (Ref.scTotBelow threads).safe (returns 1 0) {1, 0} (program.den (env 1 0)) (initial 1 0) :=
  separation (by decide) (by simp) (by simp)

theorem invalid_rules : ¬ (Ref.scTotBelow threads).Acquire True ∧ ¬ (Ref.scTotBelow threads).Seq :=
  ⟨not_acquire, not_seq⟩

/-- Test the boundary on the designated standard thread model at the same two levels. -/
theorem standard_excludes_choice (φ : (Designated.SC.Std.thr ℕ).Fml) :
    ¬ (cell World 0 (halfCell false (⟨.emp, 0⟩ : Std.Fml ℕ)) ∈ (Designated.SC.Std.thr ℕ).sem φ ∧
      cell World 0 (LCell.full false (⟨.emp, 1⟩ : Std.Fml ℕ)) ∈ (Designated.SC.Std.thr ℕ).sem φ) :=
  standard_not_mixed φ _ _ 0

end
end SSA.Pool.AcquireChoice.Client
