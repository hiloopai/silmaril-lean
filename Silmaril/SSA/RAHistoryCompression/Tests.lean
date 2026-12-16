module

import Silmaril.SSA.RAHistoryCompression.Thms

/-! Public clients for Neel Krishnaswami's RA-F question. -/

open SSA SSA.RAF

-- Specialize to the initial state of the paper.
example {es : List (Label ℕ ℕ)} {D : Finset ℕ} (h : FreshTrace ∅ es D) :
    (∃ n S, Trace CompactStep .empty (FMap.single 0 .zero) es n S) ↔
    (∃ K T, Trace FullStep (fun _ => .empty) (FMap.single 0 .zero) es K T) :=
  trace_iff initial (initial_tables 0) h

-- Read 7 from an inherited view, free the address, then attempt
-- another read. Both machines witness an invalid access.
example (x : ℕ) :
    let T : Table ℕ ℕ := FMap.single 0 .zero
    let es : List (Label ℕ ℕ) :=
      [.act 0 (.alloc x (.num 7)), .fork 0 1, .act 1 (.read x (.num 7)), .act 0 (.free x)]
    ReachesFault CompactStep CompactFault .empty T es 1 (.read x (.num 7)) ∧
      ReachesFault FullStep FullFault (fun _ => .empty) T es 1 (.read x (.num 7)) := by
  let V := RA.View.zero.set x 1
  let m := RAV.wr .empty x 1 Nat.one_pos (.num 7) .zero
  have hr : CompactStep m V (.read x (.num 7)) m (V ⊔ V) := by
    exact ⟨_, RAV.step_read (RAV.wr_val_self ..) (by simp [V]), by simp; rfl⟩
  have hf : CompactStep m V (.free x) (m.erase x) V :=
    ⟨_, RAV.step_free (RAV.wr_val_self ..) (by simp [V]), rfl⟩
  let es : List (Label ℕ ℕ) :=
    [.act 0 (.alloc x (.num 7)), .fork 0 1, .act 1 (.read x (.num 7)), .act 0 (.free x)]
  have ok : FreshTrace ∅ es {x} := by
    refine .act (by simp [Event.allowed, Val.supp_num]) (.fork (.act trivial (.act trivial ?_)))
    simp only [Event.reserve, Val.supp_num, Finset.union_empty]
    exact .nil
  have bad : ReachesFault CompactStep CompactFault .empty (FMap.single 0 .zero) es 1 (.read x (.num 7)) := by
    refine ⟨m.erase x, _, V ⊔ V, .act (FMap.val_single_self ..) (alloc_one x 7).1
      (.fork (FMap.val_insert_self ..) (by simp)
        (.act (FMap.val_insert_self ..) hr (.act (by simp [V]) hf .nil))), by simp, ?_⟩
    exact RAV.step_read_none (FMap.val_erase_self ..)
  exact ⟨bad, (reachesFault_iff initial (initial_tables 0) ok 1 _).mp bad⟩

-- A fork between the two writes can expose the intermediate clock.
example (x : ℕ) :
    FullFault (initAt (fun _ => .empty) .zero x 1 2 (.num 7)) (RA.View.zero.set x 1) (.read x (.num 7)) ∧
      ¬ReachesFault CompactStep CompactFault .empty (FMap.single 0 .zero)
        [.act 0 (.alloc x (.num 7)), .fork 0 1] 1 (.read x (.num 7)) := by
  obtain ⟨_, _, _, _, _, _, bad⟩ :=
    fork_before_init (T := FMap.single (0 : ℕ) .zero) (i := 0) (j := 1) (J := fun _ => .empty)
      (x := x) (a := 1) (t := 2) (FMap.val_single_self ..) (by simp) rfl (by decide) (by decide) (.num 7)
  exact ⟨bad, alloc_then_fork_safe _ _ 0 1 x (.num 7)⟩
