module

public import Silmaril.Proofs.SSA.RARelease.Overwrite.Absorb
public import Silmaril.Proofs.SSA.RARelease.Overwrite.Necessity
public import Silmaril.Proofs.SSA.RARelease.Overwrite.Pinned
public import Silmaril.Proofs.SSA.RARelease.Overwrite.Concrete
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness

/-! Supply a represented part and a concrete seed for every location
and payload, including single-valued types. -/

@[expose] public section

namespace SSA.RARelease.Overwrite.Proofs

open RADKL Traces Nom
variable {n : ℕ} {V : Type}

private theorem example_store (i : Fin n) (w : V) :
    ∃ t, t.Valid ∧ store i w t () := by
  classical
  let z : View n := fun _ => 0
  let old (j : Fin n) : Msg n V := ⟨j, w, -1, z⟩
  let μ := Finset.univ.image old
  have inμ (j) : old j ∈ μ := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have mem {d} (h : d ∈ μ) : d = old d.loc := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h
    rfl
  have ha : Down μ z := fun j => ⟨old j, inμ j, rfl, rfl, le_rfl⟩
  have ok : ValidMem μ := by
    refine ⟨⟨_, inμ i⟩, ?_, ?_, ?_, ?_⟩
    · intro d h
      rw [mem h]
      exact neg_lt_zero.mpr zero_lt_one
    · intro d h e k eq ne
      exact (ne ((mem h).trans ((congrArg old eq).trans (mem k).symm))).elim
    · intro d h
      rw [mem h]
      exact ha
    · intro d path e h key
      have hd : d ∈ μ := by cases path with
        | single s => exact s.1
        | tail _ s => exact s.2.1
      rw [mem hd, mem h]
      exact le_rfl
  let m : Msg n V := ⟨i, w, 0, Function.update z i 1⟩
  have time : m.time = 1 := Function.update_self ..
  have wr : Sequence.Publishes μ z m := by
    apply (Sequence.publishes_iff ok ha).mpr
    rw [time]
    refine ⟨zero_lt_one, zero_lt_one, rfl, fun d h _ => .inl ?_⟩
    rw [mem h]
    exact le_rfl
  exact ⟨_, Sequence.Proofs.one_put ok ha wr⟩

theorem separation [Nominal ℕ V] (i : Fin n) (v w : V) :
    Incl (write i w) (twice i v w) ∧
    ¬ Incl (store i w) (Traces.bind (store i v) fun _ => store i w) ∧
    ¬ Incl (Traces.Close Without (store i w)) (twiceWithout i v w) ∧
    ¬ (raW ℕ V).Refines (emit () [(i, w)]) (emit () [(i, v), (i, w)]) (compatible n V) := by
  obtain ⟨t, ok, st⟩ := example_store i w
  refine ⟨absorb i v w, fun inc => disjoint st (inc _ _ st),
    fun inc => necessary st (inc _ _ (.seed ok st)), ?_⟩
  obtain ⟨s, hit, _⟩ := ok.last
  obtain ⟨h, rep⟩ := represents_exists (ok.mem s hit).1 (ok.first s hit) (ranks_rank s.1)
  have pre : h ∈ compatible n V := ⟨_, _, _, rep⟩
  intro ref
  have eq := ((framed_iff ⟨h, pre, pre⟩).mp ref).1
  cases congrArg List.length eq

end SSA.RARelease.Overwrite.Proofs
