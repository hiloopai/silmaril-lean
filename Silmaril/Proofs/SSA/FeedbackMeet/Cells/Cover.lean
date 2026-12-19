module

public import Silmaril.SSA.FeedbackMeet.Cells.Defs
import Silmaril.SSA.FeedbackMeet.Limits.Thms
import Silmaril.SSA.RecordBasis.Example.Thms

/-! # Adding all frames still leaves incompatible choices

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cells.Proofs

open Ref SSA.Std HeapTypicality RecordBasis.Example ReturningRecords.Scheduler
open SepAlg

theorem no_cover : ¬ BaseRecordEquality.Covered first second := by
  rintro ⟨⟨⟨_, _, hl, hr, ok, separate⟩, _⟩, _⟩
  obtain ⟨p, q, f, g, w, hp, hq, a, b, hp', hq'⟩ :=
    Limits.conflict (cells_reduced Nat.zero_ne_one) (δ := ((), 6))
      ⟨Heap.single 9 (.num 0), .inl ⟨9, rfl⟩⟩
  have left := ok ((), 6) (.inl ⟨p, emp, hp, trivial, join_emp p⟩)
  have right := ok ((), 6) (.inr ⟨q, emp, hq, trivial, join_emp q⟩)
  exact separate _ _ _ _ _ _ (left.resolve_right (fun e => hp' (hr _ e)))
    (right.resolve_left (fun e => hq' (hl _ e))) (join_comm a) (join_comm b)

end SSA.FeedbackMeet.Cells.Proofs
