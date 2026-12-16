module

public import Silmaril.Proofs.SSA.Refinement.Uniform.LoopSteps
public import Silmaril.SSA.Refinement.Uniform.Observer.Defs

/-!
# The observer checks a prefix of the global ledger

Adapts the Silmaril `LocalPoolUniformity` argument to the designated machine.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

abbrev RunState := States observer
noncomputable abbrev watch := system observer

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
  rw [initial, supp_prod, supp_world, supp_emp, Finset.union_empty]
  exact supp_emp

theorem startObserver : Start observer {0} Tbl.nil 0 initial none 0 :=
  ⟨named _, Finset.mem_singleton_self _, Tbl.supports_nil, by simp [suppInitial],
    (fun _ h => by cases h), fun _ _ => rfl⟩

theorem startFit (c : Code Unit) : FitsAt sem (start c) (observer.part 0) initial :=
  fitsAt_closed (join_emp initial)

variable {s : RunState} {σ : Config Unit} {z z' : Share} {j i : ℕ}
  {k : ℤ} {v : Rank ⊕ ℤ} {w w' : World}

theorem fitCheck (h : FitsAt sem σ (observer.part j) z) : j ≤ z.1.val.2.2.n := by
  obtain ⟨g, _, hj⟩ := Cfg.take_env h.prod
  have he : j + g.1.val.2.2.n = z.1.val.2.2.n := hj.1.2.2.2
  omega

theorem sameLedger (h : FitsAt sem σ (observer.part j) z) (h' : FitsAt sem σ (observer.part i) z') :
    z'.1.val.1 = z.1.val.1 := by
  obtain ⟨g, hg, hj⟩ := Cfg.take_env h.prod
  obtain ⟨g', hg', hj'⟩ := Cfg.take_env h'.prod
  obtain rfl := hg.func (Cfg.env_others hg')
  exact join_func hj'.1.1 hj.1.1

theorem liveIndex {b t} (h : Live b σ t i) (hf : FitsAt sem σ (observer.part j) z) :
    z.1.val.2.1.n = i + 1 := by
  cases h with
  | ready h hp =>
    obtain ⟨_, _, hj⟩ := frameAt hf h.here
    exact writer_of_join (hp.symm ▸ rfl) hj.1
  | pending h hp =>
    obtain ⟨_, _, hj⟩ := frameAt hf h.here
    exact writer_of_join (hp.symm ▸ rfl) hj.1

theorem grownMap (h : Writes w k i v w') :
    w'.val.1 = w.val.1.insert k ⟨(i, v)⟩ := by
  have hi := h.2
  have hk := Finset.disjoint_left.1 (FMap.join_excl_disjoint hi.1) (Finset.mem_singleton_self k)
  exact join_func (join_comm hi.1) (FMap.join_single_of_not_mem hk)

theorem sameReader (h : Writes w k i v w') : w'.val.2.2.n = w.val.2.2.n := by
  have e : 0 + w.val.2.2.n = w'.val.2.2.n := h.2.2.2.2
  omega

theorem tick (hf : FitsAt sem s.2.1 (observer.part s.2.2) z)
    (hc : z.1.val.2.1.n = s.2.2 + 2) (hr : z.1.val.2.2.n = s.2.2)
    (hv : PoolTraces.Uniformity.Valid z.1.val.1) :
    ∃ (u : RunState) (z' : Share), watch.move s true u ∧ u.2.2 = s.2.2 + 1 ∧
      u.2.1 = s.2.1 ∧ FitsAt sem u.2.1 (observer.part u.2.2) z' ∧
      z'.1.val.2.2.n = u.2.2 ∧ z'.1.val.1 = z.1.val.1 := by
  obtain ⟨D, σ, j⟩ := s
  change ℕ at j
  change z.1.val.2.1.n = j + 2 at hc
  change z.1.val.2.2.n = j at hr
  let w : World := ⟨(z.1.val.1, z.1.val.2.1, ⟨j + 1⟩),
    .inr (by change j + 1 < z.1.val.2.1.n; omega), fun _ _ _ _ _ _ => hv _ _ _ _ _⟩
  obtain ⟨g, hg, hj⟩ := Cfg.take_env hf.prod
  have he : j + g.1.val.2.2.n = z.1.val.2.2.n := hj.1.2.2.2
  have hg0 : g.1.val.2.2.n = 0 := by omega
  have hj' : Join (observer.part (j + 1)) g (w, z.2) :=
    ⟨⟨hj.1.1, hj.1.2.1, .inr hg0, by change j+1+g.1.val.2.2.n = j+1; omega⟩, hj.2⟩
  have hf' : FitsAt sem σ (observer.part (j + 1)) (w, z.2) := by
    refine ⟨?_, ⟨hf.agree.hdls, hf.agree.cells, hf.agree.runs, hf.agree.stopped⟩, hf.good, hf.out⟩
    rw [Cfg.part_env σ (observer.part j)]
    exact BigJoin.replace Cfg.env_mem_slots hg hj'
  exact ⟨_, _, .mk hf ⟨rfl, rfl, rfl, rfl, rfl⟩ (.quiet rfl) ⟨_, hf'⟩ (Finset.disjoint_empty_left _),
    rfl, rfl, hf', rfl, rfl⟩

end Proofs

end SSA.Refinement.Uniform
