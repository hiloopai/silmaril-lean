module

public import Silmaril.SSA.LocalDivergence.Relay.WorkerRun.Defs
import Silmaril.SSA.LocalDivergence.Relay.Owned.Thms
import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
import Silmaril.SSA.LocalDivergence.Relay.Turns.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms

/-!
# Constructing finite worker runs in Neel Krishnaswami's pool calculus

See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.WorkerRun
open Nom Pool SepAlg
open scoped ProdAlg

variable {D B N : Finset ℤ} {σ σ' : Config Unit} {t : ℤ}

theorem step (hs : Stable D σ) (h : Step engine sem σ emp t B N σ')
    (hd : Disjoint B D) : Path D σ (D ∪ N) σ' ∧ Stable (D ∪ N) σ' ∧ Keeps t σ σ' := by
  obtain ⟨z, hf⟩ := hs.good.fits
  have hz : supp z.1 ⊆ D := hs.known.supp_whole hf
  have he : (sys engine sem still).step (D, σ, ()) (D ∪ N, σ', ()) := by
    rw [← Finset.union_eq_left.mpr (hz.trans Finset.subset_union_left)]
    exact .mk hf h (hd.mono_right (Finset.union_subset Finset.Subset.rfl hz))
  refine ⟨.single he, ⟨Good.step hs.good h hd, Known.step w1 hs.known he⟩, ?_⟩
  rintro v ⟨c, p⟩ hv heq
  have hvD := (Cfg.supports_thr hs.known.pool heq).1
  exact (h.pool_val_other hv (Finset.disjoint_right.mp hd hvD)).trans heq

variable {w : Worker} {a u : Task} {m m' : Msg} {x : ℤ} {n i : ℕ}

/-- Between taking and releasing the channel the worker owns the indicated phase. -/
private def Working (σ : Config Unit) (t : ℤ) (w : Worker) (i : ℕ) (k : Phase) : Prop :=
  σ.lk.val wire = some (.channel, .held) ∧
    ∃ p, σ.pool.val t = some (work w k, p) ∧ Owned w i k p

private abbrev Segment (t : ℤ) (D : Finset ℤ) (σ : Config Unit) (D' : Finset ℤ)
    (σ' : Config Unit) := Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps t σ σ'

private theorem append {D' D'' : Finset ℤ} {σ'' : Config Unit}
    (h : Segment t D σ D' σ') (h' : Segment t D' σ' D'' σ'') : Segment t D σ D'' σ'' :=
  ⟨h.1.trans h'.1, h'.2.1, fun hv he => h'.2.2 hv (h.2.2 hv he)⟩

/-- Acquiring the channel transfers its exclusive register. The worker must read that message. -/
private theorem listen (hs : Stable D σ) (hw : OnWire σ m) (ha : ActorAt σ t w a) :
    ∃ D' σ' i, Segment t D σ D' σ' ∧ Working σ' t w i (respond w a m) := by
  obtain ⟨p, i, ht, hp⟩ := ha
  rw [work_take] at ht
  obtain ⟨p₁, hact, h₁⟩ := step_acquire hs.good ht hw
  obtain ⟨_, hf⟩ := hs.good.fits
  obtain ⟨-, -, hr, ho⟩ := Owned.take_act hp hf.good hact
  obtain ⟨q, hq, -, hk⟩ := Owned.look_read ho
  have heq : q = m := congrArg Excl.val (Option.some.inj (hq.symm.trans (payload_sub hr)))
  subst q
  let σ₁ := (σ.withTbl (σ.toTbl.lkIns wire (.channel, .held))).setThr t (work w (.look a)) p₁
  have ht₁ : σ₁.pool.val t = some (work w (.look a), p₁) := FMap.val_insert_self ..
  rw [work_look] at ht₁
  have s₁ := step hs h₁ (by simp)
  have h₂ := step_read s₁.2.1.good ht₁ hq
  have s₂ := step s₁.2.1 h₂ (by simp)
  exact ⟨_, _, i, append s₁ s₂, FMap.val_insert_self .., _, FMap.val_insert_self .., hk⟩

/-- The certificate starts free. Acquiring it restores the credential and gives the held badge. -/
private theorem certify (hs : Stable D σ) (ha : Working σ t w i (.make x n u)) :
    ∃ D' σ' ℓ, Segment t D σ D' σ' ∧ Working σ' t w i (.write (.proof ℓ w.id x n) u) := by
  obtain ⟨hw, p, ht, hp⟩ := ha
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (insert wire D)
  have hne : wire ≠ ℓ := fun he => hℓ (he ▸ Finset.mem_insert_self wire D)
  have hd : ℓ ∉ D := fun h => hℓ (Finset.mem_insert_of_mem h)
  rw [work_make] at ht
  obtain ⟨r, p₁, hact, h₁⟩ := step_newLock hs.good hs.known.pool ht hd
  have ho := (Owned.make_act hp hact).2
  let f := Formula.sign w.id x n
  let σ₁ := (σ.withTbl (σ.toTbl.lkIns ℓ (f, .free r))).setThr t (work w (.collect x n u ℓ)) p₁
  have ht₁ : σ₁.pool.val t = some (work w (.collect x n u ℓ), p₁) := FMap.val_insert_self ..
  have hl₁ : σ₁.lk.val ℓ = some (f, .free r) := FMap.val_insert_self ..
  rw [work_collect] at ht₁
  have s₁ := step hs h₁ (Finset.disjoint_singleton_left.mpr hd)
  obtain ⟨p₂, hact', h₂⟩ := step_acquire s₁.2.1.good ht₁ hl₁
  obtain ⟨_, hf⟩ := s₁.2.1.good.fits
  have hk := (Owned.collect_act ho hf.good hact').2.2.2
  have s₂ := step s₁.2.1 h₂ (by simp)
  refine ⟨_, _, ℓ, append s₁ s₂, ?_, _, FMap.val_insert_self .., hk⟩
  simpa only [Cfg.setThr, Cfg.withTbl, Tbl.lkIns, FMap.val_insert_of_ne _ hne] using hw

/-- Release deposits the exact outgoing payload, including any newly acquired badge. -/
private theorem emit (hs : Stable D σ) (ha : Working σ t w i (.write m u)) :
    ∃ D' σ', Segment t D σ D' σ' ∧ OnWire σ' m ∧ ActorAt σ' t w u := by
  obtain ⟨hw, p, ht, hp⟩ := ha
  rw [work_write] at ht
  have h₁ := step_write hs.good ht
  let p₁ : PartR := (some ⟨m⟩, p.2)
  let σ₁ := σ.setThr t (work w (.give m u)) p₁
  have ht₁ : σ₁.pool.val t = some (work w (.give m u), p₁) := FMap.val_insert_self ..
  rw [work_give] at ht₁
  have s₁ := step hs h₁ (by simp)
  obtain ⟨r, p₂, hact, h₂⟩ := step_release s₁.2.1.good ht₁ hw
  obtain ⟨rfl, -, -, hk⟩ := Owned.give_act (Owned.write_update hp).2 hact
  have s₂ := step s₁.2.1 h₂ (by simp)
  exact ⟨_, _, append s₁ s₂, FMap.val_insert_self .., _, i, FMap.val_insert_self .., hk⟩

theorem send_turn (hs : Stable D σ) (hw : OnWire σ m) (ha : ActorAt σ t w a)
    (hr : respond w a m = .write m' u) :
    ∃ D' σ', Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps t σ σ' ∧ OnWire σ' m' ∧ ActorAt σ' t w u := by
  obtain ⟨D₁, σ₁, i, s₁, hk⟩ := listen hs hw ha
  rw [hr] at hk
  obtain ⟨D', σ', s₂, hw', ha'⟩ := emit s₁.2.1 hk
  obtain ⟨hpath, hs', hkeeps⟩ := append s₁ s₂
  exact ⟨D', σ', hpath, hs', hkeeps, hw', ha'⟩

theorem issue_turn (hs : Stable D σ) (hw : OnWire σ m) (ha : ActorAt σ t w a)
    (hr : respond w a m = .make x n u) :
    ∃ D' σ' ℓ, Path D σ D' σ' ∧ Stable D' σ' ∧ Keeps t σ σ' ∧
      OnWire σ' (.proof ℓ w.id x n) ∧ ActorAt σ' t w u := by
  obtain ⟨D₁, σ₁, i, s₁, hk⟩ := listen hs hw ha
  rw [hr] at hk
  obtain ⟨D₂, σ₂, ℓ, s₂, hk'⟩ := certify s₁.2.1 hk
  obtain ⟨D', σ', s₃, hw', ha'⟩ := emit s₂.2.1 hk'
  obtain ⟨hpath, hs', hkeeps⟩ := append s₁ (append s₂ s₃)
  exact ⟨D', σ', ℓ, hpath, hs', hkeeps, hw', ha'⟩

end SSA.LocalDivergence.Relay.Proofs.WorkerRun
