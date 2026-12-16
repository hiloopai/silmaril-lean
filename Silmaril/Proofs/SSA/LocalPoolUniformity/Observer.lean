module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Progress

/-! The observer changes only its checkpoint. The pool fits the new part
exactly when the updated whole is admissible. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool Pool.PoolTraces.Uniformity
open scoped ProdAlg

abbrev RunState := State observer
noncomputable abbrev watch (m : Mode) := system m observer

theorem named (D : Finset ℤ) : observer.Named D where
  part π _ _ := Prod.ext (Subtype.ext (Prod.ext (NomSepAlg.smul_emp π).symm rfl)) (NomSepAlg.smul_emp π).symm
  move := by
    rintro _ _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨Finset.map_empty _, Finset.map_empty _, rfl, rfl, rfl⟩
  known _ _ _ _ _ _ h := h.1 ▸ Finset.empty_subset _
  made := by
    rintro _ _ _ _ _ _ _ _ _ ⟨_, _, rfl, _⟩
    exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  fresh _ _ _ _ _ _ h := by rw [h.2.2.1]; exact Finset.empty_subset _

theorem suppInitial : supp (𝔸 := ℤ) initial = ∅ := by
  rw [show initial = (clock 0, emp) from rfl, supp_prod, suppOwner, supp_emp, Finset.union_empty]

theorem startObserver : Start observer {0} Tbl.nil 0 initial none 0 :=
  ⟨named _, Finset.mem_singleton_self _, Tbl.supports_nil, by simp [suppInitial],
    (fun _ h => by cases h), fun _ _ => rfl⟩

def emptyLedger : World :=
  ⟨(emp, some ⟨0⟩, some ⟨0⟩), by
    intro j hj
    obtain rfl := Excl.mk.inj (Option.some.inj hj)
    exact ⟨fun _ _ => Nat.zero_le _, fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim⟩⟩

theorem startFit (c : Code Unit) : FitsAt sem (start c) (observer.part 0) (emptyLedger, emp) :=
  fitsAt_closed ⟨⟨join_emp _, rfl, rfl⟩, join_emp _⟩

variable {m : Mode} {s u : RunState} {σ : Config Unit} {z z' : Share} {j i : ℕ}
  {k : ℤ} {v : Rank ⊕ ℤ} {w w' : World}

theorem fitCheck (h : FitsAt sem σ (observer.part j) z) : z.1.val.2.2 = some ⟨j⟩ := by
  obtain ⟨_, _, hj⟩ := Cfg.take_env h.prod
  exact (regFull hj.1.2.2).2

theorem sameLedger (h : FitsAt sem σ (observer.part j) z) (h' : FitsAt sem σ (observer.part i) z') :
    z'.1.val.1 = z.1.val.1 := by
  obtain ⟨g, hg, hj⟩ := Cfg.take_env h.prod
  obtain ⟨g', hg', hj'⟩ := Cfg.take_env h'.prod
  obtain rfl := hg.func (Cfg.env_others hg')
  exact join_func hj'.1.1 hj.1.1

theorem liveIndex {b t} (h : Live b σ t i) (hf : FitsAt sem σ (observer.part j) z) :
    z.1.val.2.1 = some ⟨i⟩ := by
  cases h with
  | ready h hp =>
    obtain ⟨_, _, hj⟩ := frameAt hf h.here
    exact clockIndex (hp ▸ hj.1)
  | pending h hp =>
    obtain ⟨_, _, hj⟩ := frameAt hf h.here
    have hh := hp ▸ hj.1
    exact (regFull hh.2.1).2

theorem grownMap (h : Growth k (i, v) w w') :
    w'.val.1 = w.val.1.insert k ⟨(i, v)⟩ := by
  obtain ⟨g, hc, hi⟩ := h
  rw [clockMap hc]
  have hk := Finset.disjoint_left.1 (FMap.join_excl_disjoint hi.1) (Finset.mem_singleton_self k)
  exact join_func (join_comm hi.1) (FMap.join_single_of_not_mem hk)

theorem tick (hf : FitsAt sem s.2.1 (observer.part s.2.2) z)
    (hc : z.1.val.2.1 = some ⟨s.2.2 + 1⟩) (hv : Valid z.1.val.1) :
    ∃ (u : RunState) (z' : Share), (watch m).move s true u ∧ u.2.2 = s.2.2 + 1 ∧
      u.2.1 = s.2.1 ∧ FitsAt sem u.2.1 (observer.part u.2.2) z' ∧ z'.1.val.1 = z.1.val.1 := by
  obtain ⟨D, σ, j⟩ := s
  let w : World := ⟨(z.1.val.1, z.1.val.2.1, some ⟨j + 1⟩), by
    intro l hl
    obtain rfl := Excl.mk.inj (Option.some.inj hl)
    refine ⟨fun i hi => ?_, fun _ _ _ _ _ _ => hv _ _ _ _ _⟩
    exact le_of_eq (Excl.mk.inj (Option.some.inj (hc.symm.trans hi)))⟩
  obtain ⟨g, hg, hj⟩ := Cfg.take_env hf.prod
  have hj' : Join (observer.part (j + 1)) g (w, z.2) :=
    ⟨⟨hj.1.1, hj.1.2.1, (regFull hj.1.2.2).1.symm ▸ OJoin.none_right _⟩, hj.2⟩
  have hf' : FitsAt sem σ (observer.part (j + 1)) (w, z.2) := by
    refine ⟨?_, ⟨hf.agree.hdls, hf.agree.cells, hf.agree.runs, hf.agree.stopped⟩, hf.good, hf.out⟩
    rw [Cfg.part_env σ (observer.part j)]
    exact BigJoin.replace Cfg.env_mem_slots hg hj'
  exact ⟨_, _, .mk hf ⟨rfl, rfl, rfl, rfl, rfl⟩ (.quiet rfl) ⟨_, hf'⟩ (Finset.disjoint_empty_left _),
    rfl, rfl, hf', rfl⟩

end SSA.LocalPoolUniformity.Proofs
