module

public import Silmaril.Proofs.SSA.RARelease.Sequence.Compact
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness
import Mathlib.Tactic.NormNum

/-! A late read distinguishes two programs, including in the whole
abstract denotation. Tightening the environment interval removes the
operational witness without changing a single pinned cell. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL Sequence.Boundary
open RADKL.Boundary (pair recent old valid_pair)

theorem ret_value {n} {V X : Type} {x y : X} {t : Trace n V}
    (h : Traces.reads (.ret x) t y) : y = x := by
  obtain ⟨_, _, _, rfl, h⟩ := h
  induction h with
  | seed _ h => exact h.choose_spec.2.2
  | step _ _ _ ih => exact ih

theorem close_value {n} {V X : Type} {R P} {x y : X} {t : Trace n V}
    (h : Traces.Close R P t y) (fixed : ∀ s, P s y → y = x) : y = x := by
  induction h with
  | seed _ h => exact fixed _ h
  | step _ _ _ ih => exact ih fixed

theorem forward_value {n} {V : Type} {i : Fin n} {v u : V} {t : Trace n V}
    (h : (forward i v).abstractDen t u) : u = v := by
  apply close_value h
  intro s hit
  apply close_value hit
  rintro _ ⟨_, _, _, _, ret, _⟩
  exact ret_value ret

theorem valid : ValidMem (pair 1) := valid_pair _ (by decide) (by decide)
theorem down : Down (pair 1) old.view := valid.causal _ (by simp [pair])

theorem gap_run :
    Run (readback 0 false) (pair 1) old.view filled (recent 1).view true := by
  have wr : Publishes (pair 1) old.view middle := by
    apply publish valid down (by decide) (by decide)
    · funext j
      have : j = 0 := Subsingleton.elim _ _
      subst j
      simp [middle, Msg.time]
    · norm_num [pair, old, recent, middle, Msg.time]
  apply Run.put middle wr
  have le : middle.view ≤ (recent 1).view := fun _ => by change (1 : ℚ) ≤ 2; decide
  have rd : Eval filled (.load 0) middle.view (recent 1).view true := by
    refine .ask (recent 1) (subset_extend (by simp [pair])) rfl (by decide) ?_
    rw [sup_of_le_right le]
    exact .ret
  exact .get rd .ret

theorem excludes (t : Trace 1 Bool) : ¬ (forward 0 false).abstractDen t true :=
  fun h => Bool.noConfusion (forward_value h)

theorem negative :
    ¬ (raW ℕ Bool).Refines (readback (n := 1) 0 false).tree (forward (n := 1) 0 false).tree
      (compatible 1 Bool) ∧
    ¬ Traces.Incl (readback (n := 1) 0 false).concrete (forward 0 false).concrete ∧
    ¬ Traces.Incl (readback (n := 1) 0 false).abstractDen (forward 0 false).abstractDen := by
  obtain ⟨ok, tr⟩ := gap_run.sound valid down
  exact ⟨fun ref => excludes _ (refines_trace ref valid down gap_run).2,
    fun inc => excludes _ (.seed ok (inc _ _ tr)),
    fun inc => excludes _ (inc _ _ (.seed ok tr))⟩

theorem same_packing {c h} (rep : Represents c (pair 1) old.view h) :
    Represents c (pair 0) old.view h := by
  have v := valid_pair 0 (by decide) (by decide)
  refine ⟨v, v.causal _ (by simp [pair]), ?_, rep.reader, fun i => ?_⟩
  · simpa [Ranks, pair, recent, Msg.time]
      using rep.ranks
  obtain ⟨H, key, data⟩ := rep.cells i
  exact ⟨H, key, by simpa [History, pair, recent, Msg.time] using data⟩

theorem no_gap {ρ w} : ¬ Run (readback 0 false) (pair 0) old.view ρ w true := by
  intro r
  generalize ep : readback (n := 1) 0 false = p at r
  cases r with
  | ret => cases ep
  | get => cases ep
  | put m wr tail =>
    obtain ⟨_, val, rfl⟩ := Prog.put.inj ep
    have gt : 2 < m.time := by
      rcases wr.valid.apart (recent 0) (subset_extend (by simp [pair])) m in_extend
        (Subsingleton.elim _ _) (fun eq => wr.new (eq ▸ (by simp [pair]))) with before | after
      · exact before.trans_lt (wr.valid.segment _ in_extend)
      · exact (wr.advance.not_ge after).elim
    cases tail with
    | get rd rest =>
      cases rest
      cases rd with
      | ask d hit _ can result =>
        have v : d.val = true := by generalize d.val = u at result ⊢; cases result; rfl
        have le : m.time ≤ d.time := by simpa [Msg.time, Subsingleton.elim m.loc 0] using can
        rcases mem_extend.mp hit with same | oldmsg
        · rw [same, ← val] at v; cases v
        · simp only [pair, Finset.mem_insert, Finset.mem_singleton] at oldmsg
          rcases oldmsg with rfl | rfl
          · cases v
          · exact gt.not_ge le

end SSA.RARelease.Sequence.Proofs
