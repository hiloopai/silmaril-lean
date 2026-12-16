module

public import Silmaril.Proofs.SSA.RAModelBridge.Simulation
public import Silmaril.SSA.Krishnaswami.Run.Sim.Thms

public section

/-! Framed partial and total soundness for Krishnaswami's concurrent typing judgments. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg Ref
open scoped Pointwise ProdAlg
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : Config A X} {B : Finset A} {h g : Heap A} {m : Memory A}

theorem step_certified (hc : Certified root c) (hs : Step root c B d) : Certified root d := by
  obtain ⟨s, w, K⟩ := c
  obtain ⟨u, v, D⟩ := d
  obtain ⟨hs, hd, rfl⟩ := hs
  exact move_certified hc hs hd

theorem run_certified (hc : Certified root c) (hr : Run root c B d) : Certified root d := by
  induction hr with
  | refl => exact hc
  | step hs _ ih => exact ih (step_certified hc hs)

theorem run_project (hc : Certified root c) (hr : Run root c B d) :
    (Std.model A).Mt.PoolReaches c.pool c.mem.heap d.pool d.mem.heap ∧
      ∀ x, d.pool.Done x → (Std.model A).Mt.PoolExits c.pool c.mem.heap B x d.mem.heap :=
  chain_project hc.1 (fun _ _ hs => certified_current (run_certified hc hs)) hr

theorem exits_project {x : X} (hc : Certified root c) (he : Exits root c B x d) :
    (Std.model A).Mt.withSched.Exits (SSA.run c.pool) c.mem.heap B x d.mem.heap :=
  Machine.exits_of_poolExits ((run_project hc he.1).2 x he.2)

theorem diverges_project (hc : Certified root c) (hd : Diverges root c) :
    (Std.model A).Mt.PoolDiverges c.pool c.mem.heap := by
  obtain ⟨I, hi, hnext⟩ := hd
  refine ⟨fun s w => ∃ c, Certified root c ∧ I c ∧ c.pool = s ∧ c.mem.heap = w,
    ⟨c, hc, hi, rfl, rfl⟩, ?_⟩
  rintro s w ⟨d, hd, hi, rfl, rfl⟩
  rcases hnext d hi with hb | ⟨B, e, hs, he⟩
  · exact .inl hb
  · exact .inr ⟨B, _, _, move_project hd.1 (certified_current hd) hs.1,
      e, step_certified hd hs, he, rfl, rfl⟩

theorem safeD_certified {tree : (Std.thr A).Tr X} {Q : Finset A → Set (X × Part A (Heap A) (Std.Fml A))}
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hs : (Std.model A).Mt.SafeD (Std.thr A).sem Q (fun _ => ∅)
      (insert root (supp m.heap)) tree (h, emp)) : Certified root (startAt root tree m) := by
  let D : Finset A := insert root (supp m.heap)
  let p : Part A (Heap A) (Std.Fml A) := (h, emp)
  let e : Part A (Heap A) (Std.Fml A) := (g, emp)
  have hf := Pool.fitsAt_closed (sem := (Std.thr A).sem) (c := tree) (t₀ := root)
    (show Join p e (m.heap, emp) from ⟨hj, join_emp _⟩)
  have hd : root ∈ D := Finset.mem_insert_self _ _
  have hp : supp p ⊆ D := by
    rw [show supp p = supp h ∪ supp (emp : Tok A (Std.Fml A)) from supp_prod _ _,
      NomSepAlg.supp_emp, Finset.union_empty]
    exact (Finset.union_subset_left (show supp h ∪ supp g ⊆ D by
      rw [← Heap.w1 _ _ _ hj]; exact Finset.subset_insert _ _))
  refine ⟨hw, Pool.Cfg.closed root tree p, e, D, Pool.Rel.init hs hf (Finset.empty_subset _) hd,
    ?_, subset_rfl, ?_, Finset.subset_insert _ _⟩
  · intro i o hi
    cases i with
    | thr t =>
      obtain rfl := Option.some.inj hi
      by_cases ht : t = root
      · subst t
        rw [Pool.Cfg.part_thr_of (e := (tree, p)) (FMap.val_single_self _ _)]
        exact hv
      · simp only [Pool.Cfg.part, Pool.Cfg.closed, FMap.val_single_of_ne ht]
        exact fun _ hx => (Finset.notMem_empty _ hx).elim
    | ent | lock => exact fun _ hx => (Finset.notMem_empty _ hx).elim
    | _ => cases hi
  · exact Pool.Cfg.supports_iff.mpr ⟨Pool.Tbl.supports_iff.mpr ⟨FMap.supports_empty, FMap.supports_empty⟩,
      FMap.supports_single hd (Pool.supports_pair hs.supports (Pool.supports_iff_supp.mpr hp)),
      FMap.supports_empty, fun π _ => NomSepAlg.smul_emp π, FMap.supports_empty⟩

theorem correct_of_triple {P : Set (Heap A)} {Q : Set (X × Heap A)}
    (hc : Certified root c) (hh : h ∈ P) (hj : Join h g c.mem.heap)
    (ht : (Std.model A).Mt.withSched.Triple (SSA.run c.pool) P Q) : Correct root c g Q := by
  obtain ⟨hn, hpost⟩ := ht h hh g c.mem.heap hj
  exact ⟨hc, fun hf => hn (Machine.faults_of_poolFaults Std.mt_equivariant
    (faults_project hc.1 (fun _ _ hr => certified_current (run_certified hc hr)) hf)),
    fun B x d he => hpost B x _ (exits_project hc he)⟩

private theorem reaches_trans {s u v : Scheduler A X} {w w' w'' : Heap A}
    (h : (Std.model A).Mt.PoolReaches s w u w') (h' : (Std.model A).Mt.PoolReaches u w' v w'') :
    (Std.model A).Mt.PoolReaches s w v w'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

private theorem reaches_diverges {s u : Scheduler A X} {w w' : Heap A}
    (h : (Std.model A).Mt.PoolReaches s w u w') (hd : (Std.model A).Mt.PoolDiverges u w') :
    (Std.model A).Mt.PoolDiverges s w := by
  obtain ⟨I, hi, hn⟩ := hd
  refine ⟨fun r z => ∃ r' z', (Std.model A).Mt.PoolReaches r z r' z' ∧ I r' z', ⟨_, _, h, hi⟩, ?_⟩
  rintro r z ⟨r', z', hr, hh⟩
  cases hr with
  | refl =>
    rcases hn _ _ hh with hb | ⟨B, s, w, hs, hi⟩
    · exact .inl hb
    · exact .inr ⟨B, s, w, hs, s, w, .refl _ _, hi⟩
  | step hs hr => exact .inr ⟨_, _, _, hs, _, _, hr, hh⟩

theorem total_of_triple {P : Set (Heap A)} {Q : Set (X × Heap A)}
    (hc : Certified root c) (hh : h ∈ P) (hj : Join h g c.mem.heap)
    (ht : (Std.model A).Mt.withSched.TripleTotal (SSA.run c.pool) P Q) : Total root c g Q := by
  have hf := (ht.1 h hh g _ hj).1
  obtain ⟨hd, hb⟩ := ht.2 h hh g _ hj
  refine ⟨correct_of_triple hc hh hj ht.1,
    fun h => hd (Machine.diverges_of_poolDiverges Std.mt_equivariant (diverges_project hc h)),
    fun _ _ hr hs => hb (Machine.blocked_of_poolDeadlocks Std.mt_equivariant
      ⟨_, _, (run_project hc hr).1, hs⟩), ?_⟩
  intro B d hr
  have hs := (run_project hc hr).1
  have hsup : Supports (↑(supp (𝔸 := A) d.pool) : Set A) (SSA.run d.pool) :=
    fun π hπ => by rw [smul_run, supp_supports d.pool π hπ]
  obtain ⟨_, _, _, he⟩ := Machine.exists_exit (Machine.withSched_noInvent Std.mt_noInvent) hsup
    (w := d.mem.heap) (fun hf' => by
      obtain ⟨_, _, hr', hbad⟩ := Machine.poolFaults_of_faults Std.mt_equivariant hf'
      exact hf (Machine.faults_of_poolFaults Std.mt_equivariant ⟨_, _, reaches_trans hs hr', hbad⟩))
    (fun hb' => by
      obtain ⟨_, _, hr', hbad⟩ := Machine.poolDeadlocks_of_blocked Std.mt_equivariant hb'
      exact hb (Machine.blocked_of_poolDeadlocks Std.mt_equivariant ⟨_, _, reaches_trans hs hr', hbad⟩))
    (fun hd' => hd (Machine.diverges_of_poolDiverges Std.mt_equivariant
      (reaches_diverges hs (Machine.poolDiverges_of_diverges Std.mt_equivariant hd'))))
  obtain ⟨_, _, _, hex, _⟩ := Machine.poolExits_of_exits Std.mt_equivariant he
  obtain ⟨B', x, e, h, _⟩ := exits_realize (root := root) (run_wf hc.1 hr) hex
  exact ⟨B', x, e, h⟩

variable {T : Std.sig.Ty} {Q : CAssn (Std.thr A) [T]} {P : CAssn (Std.thr A) []} {φ : Fx}
    {r : CTm (Std.thr A) [] (.arr T) .reg}

theorem valid_certified (hvalid : CValidReg (.arr T Q φ) r P)
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Certified root (startAt root (r.den PUnit.unit) m) := by
  let D : Finset A := insert root (supp m.heap)
  have hγ : supp (𝔸 := A) (PUnit.unit : (Std.model A).env []) ⊆ D :=
    (supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _)
  have hpD : supp (𝔸 := A) ((h, emp) : Part A (Heap A) (Std.Fml A)) ⊆ D := by
    rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact (Finset.union_subset_left (show supp h ∪ supp g ⊆ D by
      rw [← Heap.w1 _ _ _ hj]; exact Finset.subset_insert _ _))
  exact safeD_certified hw hj hv (hvalid PUnit.unit _ hp D hγ hpD)

theorem valid_correct (hvalid : CValidReg (.arr T Q φ) r P)
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Correct root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  correct_of_triple (valid_certified hvalid hw hj hv hp) (Set.mem_singleton h) hj
    (CValidReg.run_triple Std.equivariant Heap.w1 hvalid (by rintro _ rfl; exact hp))

theorem valid_total (hvalid : CValidRegT (.arr T ((Ref.obsA (Std.thr A) [T] ⊤ ∅).star Q) φ) r P)
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Total root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPostT Q)) :=
  total_of_triple (valid_certified hvalid.forget hw hj hv hp) (Set.mem_singleton h) hj
    (CValidRegT.run_tripleTotal Std.equivariant Heap.w1 hvalid (by rintro _ rfl; exact hp))

variable {E : CEffAlg (Std.thr A)} {Ax : CAx (Std.thr A)} {ε : E.E []}

theorem typed_correct
    (hr : CDerOn (Std.specs A) E Ax CRule.NoEqEffect (.reg .part (.arr T Q φ) r P ε))
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Correct root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPost Q (Obs.obs ⊤ ∅))) :=
  valid_correct (CDerOn.valid_std Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.localAct
    Std.specs_valid (fun h => h.1 rfl) (fun h => h.2 rfl) hr).1 hw hj hv hp

theorem typed_total
    (hr : CDerOn (Std.specs A) E Ax CRule.NoEqEffect
      (.reg .tot (.arr T ((Ref.obsA (Std.thr A) [T] ⊤ ∅).star Q) φ) r P ε))
    (hw : m.WF) (hj : Join h g m.heap) (hv : Sees m (.inl root) h)
    (hp : ((h, emp), Obs.obs ⊤ ∅) ∈ P.sat PUnit.unit) :
    Total root (startAt root (r.den PUnit.unit) m) g (Machine.plus (exitPostT Q)) :=
  valid_total (CDerOn.valid_std Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.localAct
    Std.specs_valid (fun h => h.1 rfl) (fun h => h.2 rfl) hr).1 hw hj hv hp

end
end SSA.RAModelBridge.Proofs
