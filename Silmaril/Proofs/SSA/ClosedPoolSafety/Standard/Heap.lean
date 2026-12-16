module

public import Silmaril.SSA.ClosedPoolSafety.Standard.Defs
import Silmaril.Proofs.SSA.ClosedPoolSafety.Standard.Strengthen
import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms

/-!
# Pool progress with the heap equations

Use Neel Krishnaswami's equality at a type for the original effect
interpretation. Total-mode progress is unconditional. For all-runs
nonblocking in partial mode, check availability only at inhale nodes.
-/

public section

namespace SSA.ClosedPoolSafety.Proofs

open Nom SepAlg Ref SSA.Std Machine
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

private theorem baseStep (a : (asig 𝔸).Act) (w : Heap 𝔸) :
    (mach 𝔸).step a w ≠ some ∅ := by
  obtain ⟨k, v⟩ := a
  cases k with
  | read =>
    revert v
    intro (v : 𝔸)
    rw [SSA.Std.step_read]
    cases w.val v with
    | none => exact nofun
    | some _ => exact fun e => Set.singleton_ne_empty _ (Option.some.inj e)
  | write =>
    revert v
    intro (v : 𝔸 × Val 𝔸)
    obtain ⟨l, x⟩ := v
    rw [SSA.Std.step_write]
    split
    · exact fun e => Set.singleton_ne_empty _ (Option.some.inj e)
    · exact nofun
  | free =>
    revert v
    intro (v : 𝔸)
    rw [SSA.Std.step_free]
    split
    · exact fun e => Set.singleton_ne_empty _ (Option.some.inj e)
    · exact nofun
  | alloc =>
    revert v
    intro (v : Val 𝔸)
    rw [SSA.Std.step_alloc]
    intro h
    obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w ∪ supp (𝔸 := 𝔸) v)
    have ⟨hw, hv⟩ := not_or.mp (mt Finset.mem_union.2 hl)
    refine Set.Nonempty.ne_empty ?_ (Option.some.inj h)
    exact ⟨_, l, hw, hv, rfl⟩
  | ch =>
    revert v
    intro (v : PUnit)
    rw [SSA.Std.step_ch]
    intro h
    refine Set.Nonempty.ne_empty ?_ (Option.some.inj h)
    exact ⟨_, .inl rfl⟩

private theorem notEmpty {Y : Type} (O : Set Y) : orFault O ≠ some ∅ := by
  unfold orFault
  split <;> simp_all

theorem step_empty_iff (a : (model 𝔸).sig.Act) (w : Heap 𝔸) :
    (model 𝔸).M.step a w = some ∅ ↔ ¬ hasResources w a := by
  constructor
  · intro he ha
    obtain ⟨k, v⟩ := a
    cases k with
    | inl f => exact baseStep ⟨f, v⟩ w he
    | inr f =>
      cases f with
      | inhale A =>
        obtain ⟨x, p, wp, hp, hj⟩ := ha
        exact (inhaleSet_nonempty w2 v hp ⟨wp, hj⟩).ne_empty (Option.some.inj he)
      | exhale A => exact notEmpty _ he
      | observe A => exact notEmpty _ he
      | new =>
        obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := 𝔸) w)
        have hn : (newSet (𝔸 := 𝔸) w).Nonempty := ⟨_, l, hl, rfl⟩
        exact hn.ne_empty (Option.some.inj he)
  · intro ha
    obtain ⟨k, v⟩ := a
    cases k with
    | inl f => exact (ha trivial).elim
    | inr f =>
      cases f with
      | inhale A =>
        change some (inhaleSet v w) = some ∅
        congr 1
        refine Set.eq_empty_of_subset_empty ?_
        rintro _ ⟨x, p, wp, hp, hj, _⟩
        exact ha ⟨x, p, wp, hp, hj⟩
      | exhale _ | observe _ | new => exact (ha trivial).elim

theorem available_step (a : (model 𝔸).sig.Act)
    (ha : availableAction (𝔸 := 𝔸) ⟨.inl a.kind, a.arg⟩) (w : Heap 𝔸) :
    (model 𝔸).Mt.step a w ≠ some ∅ := by
  have hf : (model 𝔸).M.step a w ≠ some ∅ := fun he => (step_empty_iff a w).1 he (ha w)
  rcases (model 𝔸).mt_sub a w with he | he
  · rw [he]
    exact nofun
  · rwa [he]

theorem standard_valid {j : CJudg (thr 𝔸) (eff 𝔸)}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) j) :
    j.Valid (EffSem.std equivariant noInvent Heap.w1 localAct) := by
  exact CDer.valid_std equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq hd

variable {A : sig.Ty} {Q : CAssn (thr 𝔸) [A]} {φ : Fx} {P : CAssn (thr 𝔸) []}
  {r : CTm (thr 𝔸) [] (.arr A) .reg} {ε : Fx} {h g w w' : Heap 𝔸}
  {σ : St 𝔸 (model 𝔸).sig ((model 𝔸).ty A)}

theorem standard_enabled {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    (∀ i t, σ.tree i = some t → ¬ Ended t → σ.Enabled i) ∧
    ((∃ x, σ.Done x) ∨ ∃ i, σ.Enabled i) := by
  have hs : CEffReg (effSem 𝔸) (.arr A Q φ) r P ε := by
    have hv := standard_valid hd
    cases μ <;> exact hv.2
  exact effect_enabled (𝓔 := eff 𝔸) (ε := ε) equivariant Heap.w1 localAct hs hnb hp hj hr

theorem standard_stuck_iff {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    (model 𝔸).M.PoolStuck σ w' ↔ unavailableInhale σ w' := by
  constructor
  · rintro (⟨hn, hu⟩ | ⟨i, k, v, κ, ht, he⟩)
    · rcases (standard_enabled hd hnb hp hj hr).2 with hd' | ⟨i, hi⟩
      · exact (hn hd').elim
      · exact (hu i hi).elim
    · exact ⟨i, k, v, κ, ht, (step_empty_iff _ _).1 he⟩
  · rintro ⟨i, k, v, κ, ht, he⟩
    exact .inr ⟨i, k, v, κ, ht, (step_empty_iff _ _).2 he⟩

theorem standard_blocked_iff {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε)) (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) :
    (model 𝔸).M.withSched.Blocked (run (closedPool r)) w ↔
      ∃ τ v, (model 𝔸).M.PoolReaches (closedPool r) w τ v ∧ unavailableInhale τ v := by
  rw [blocked_run_iff (withGhost_equivariant equivariant)]
  constructor
  · rintro ⟨τ, v, hr, hs⟩
    exact ⟨τ, v, hr, (standard_stuck_iff hd hnb hp hj hr).1 hs⟩
  · rintro ⟨τ, v, hr, hs⟩
    exact ⟨τ, v, hr, (standard_stuck_iff hd hnb hp hj hr).2 hs⟩

theorem standard_nonblocking {μ : Mode}
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg μ (.arr A Q φ) r P ε))
    (hnb : ε.has .nb) (ha : Acts availableAction (r.den PUnit.unit))
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) :
    ¬ (model 𝔸).M.PoolFaults (closedPool r) w ∧ ¬ (model 𝔸).M.PoolDeadlocks (closedPool r) w := by
  have hs : CEffReg (effSem 𝔸) (.arr A Q φ) r P ε := by
    have hv := standard_valid hd
    cases μ <;> exact hv.2
  refine effect_nonblocking (𝓔 := eff 𝔸) (ε := ε) (Q := Q) (φ := φ)
    equivariant noInvent Heap.w1 localAct ?_ hnb hp hj
  intro π hπ γ q hq D hdγ hdq
  have ht := hs π hπ γ q hq D hdγ hdq
  cases π with
  | ro => exact ht
  | det => exact ht
  | nb => exact strengthen ((effSem 𝔸).laws .nb) available_step ht ha

theorem standard_total_progress
    (hd : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (.arr A ((Ref.obsA (thr 𝔸) [A] ⊤ ∅).star Q) φ) r P ε))
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    ¬ (model 𝔸).M.PoolFault σ w' ∧ ¬ (model 𝔸).M.PoolStuck σ w' ∧
      ¬ (model 𝔸).M.PoolDiverges σ w' ∧
      ((∃ x, σ.Done x) ∨ ∃ B τ v, (model 𝔸).M.PoolStep σ w' B τ v) ∧
      ∃ B x v, (model 𝔸).M.PoolExits σ w' B x v := by
  have ht := CDer.run_tripleTotal_model equivariant noInvent Heap.w1 w2 localAct specs_valid
    (teqEq 𝔸) sat_teqEq_inner keepsEff_teqEq hd (Pre := {h}) (by rintro _ rfl; exact hp)
  obtain ⟨hdv, hb⟩ := ht.2 h rfl g w hj
  exact total_progress (withGhost_equivariant equivariant) (withGhost_noInvent noInvent Heap.w1)
    (ht.1 h rfl g w hj).1 hb hdv hr

theorem standard_progress {Ax : CAx (thr 𝔸)} {μ : Mode}
    (hd : CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (.reg μ (.arr A Q φ) r P ε))
    (hnb : ε.has .nb)
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈ P.sat PUnit.unit)
    (hj : Join h g w) (hr : (model 𝔸).M.PoolReaches (closedPool r) w σ w') :
    ¬ (model 𝔸).M.PoolFault σ w' ∧ ¬ (model 𝔸).M.PoolStuck σ w' ∧
      ((∃ x, σ.Done x) ∨ (∃ i, σ.tree i = some ⊥) ∨ ∃ B σ' v, (model 𝔸).M.PoolStep σ w' B σ' v) := by
  obtain ⟨hf, hb⟩ := typed_nonblocking equivariant noInvent Heap.w1 w2 localAct specs_valid
    (fun e => e.1 rfl) (fun e => e.2 rfl) hd hnb hp hj
  have hn : ¬ (model 𝔸).M.PoolFault σ w' := fun e => hf ⟨_, _, hr, e⟩
  have hu : ¬ (model 𝔸).M.PoolStuck σ w' := fun e => hb ⟨_, _, hr, e⟩
  exact ⟨hn, hu, progress (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) hn hu⟩

end SSA.ClosedPoolSafety.Proofs
