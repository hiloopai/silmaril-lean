module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Gap
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness

/-! Even all clocks and frames of one initial history cannot simulate
an environment write to an owned key. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL Sequence.Boundary RARelease.Proofs
open RADKL.Boundary (pair recent old initial valid_initial)

theorem initial_exact {c h} (rep : Represents c initial old.view h) :
    (raW ℕ Bool).Refines (readback (n := 1) 0 false).tree (forward (n := 1) 0 false).tree {h} := by
  rintro _ rfl _ _ j
  have pre := rep.frame j
  apply introduce 0 false Prog.ret (owns pre)
  obtain ⟨H, key, data⟩ := pre.cells 0
  refine ⟨_, H, pre.reader, key, fun t gt _ s msg => ?_⟩
  obtain ⟨⟨_, _⟩, yes⟩ := Option.ne_none_iff_exists'.mp msg
  obtain ⟨m, hit, _, tm, _⟩ := (data _ _ _).mp yes
  cases Finset.mem_singleton.mp hit
  rw [← tm]
  exact (at_key (c := c) (a := old.view) 0).symm.trans_lt gt

theorem interrupted_trace :
    interrupted.Valid ∧ (readback 0 false).concrete interrupted true := by
  have start := valid_initial.causal old (by simp [initial])
  have wr : Publishes initial old.view middle := by
    apply publish valid_initial start (by decide) (by decide)
    · funext j; have : j = 0 := Subsingleton.elim _ _; subst j; simp [middle, Msg.time]
    · simp [initial, old, middle, Msg.time]
  let μ := extend initial middle
  have sub : μ ⊆ filled := by
    intro d mem
    rcases mem_extend.mp mem with rfl | hit
    · exact in_extend
    · exact subset_extend (by simp [pair, Finset.mem_singleton.mp hit])
  have fin := (gap_run.sound valid down).1
  have done : ValidMem filled := (fin.mem (pair 1, filled) (by simp)).2.1
  have ma := wr.valid.causal _ in_extend
  have le : middle.view ≤ (recent 1).view := fun _ => by change (1 : ℚ) ≤ 2; decide
  have rd : Eval filled (.load 0) middle.view (recent 1).view true := by
    refine .ask (recent 1) (subset_extend (by simp [pair])) rfl (by decide) ?_
    rw [sup_of_le_right le]; exact .ret
  obtain ⟨s, st⟩ := one_put valid_initial start wr
  have read : Run (.get 0 .ret) filled middle.view filled (recent 1).view true := .get rd .ret
  obtain ⟨t, tail⟩ := read.sound done (down_more sub ma)
  have endView : Down filled (recent 1).view := by simpa using t.last
  have ok : interrupted.Valid := by
    refine ⟨?_, by simpa [interrupted] using sub, ?_, ⟨(filled, filled), by simp [interrupted], endView⟩,
      s.order.trans le, ?_⟩
    · simpa [interrupted] using And.intro (s.mem (initial, μ) (by simp [μ])) (t.mem (filled, filled) (by simp))
    · simpa [interrupted] using And.intro start (down_more (subset_extend.trans sub) start)
    · intro u hit m mem new
      rcases List.mem_cons.mp hit with same | other
      · subst u
        obtain ⟨lo, hi, lt⟩ := s.bound _ (List.mem_singleton_self _) m mem new
        exact ⟨lo, hi.trans le, lt⟩
      · cases List.mem_singleton.mp other
        exact (new mem).elim
  exact ⟨ok, .seed ok ⟨_, _, (), st, tail, le_rfl, rfl⟩⟩

end SSA.RARelease.Sequence.Proofs
