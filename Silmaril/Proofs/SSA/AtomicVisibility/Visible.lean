module

public import Silmaril.Proofs.SSA.AtomicVisibility.Runs
public import Silmaril.SSA.WholeToken.Thms

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D : Finset A} {g z : APart A Fam Fml} {σ : St A (Atomic.asig A) X}
  {vs : Views A} {m m' : Mem A} {d : WData A (Atomic.asig A) (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml}

variable {w w' : World A Fam Fml X} {cfg cfg' : St A (Atomic.asig A) X × Views A}
  {B : Finset A} {V : RA.View A}

variable {l : A} {i : Thr A} {Q : Fam} {t₀ : ℕ}

section AnySignature

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {σ : St A S X} {d : WData A S (CMem A Fam) Fml X}

/-- A full holding is the unique positive holding. An atomic deposit
contributes a share to the extension slot, so it too would conflict. -/
private theorem owner (prod : BigJoin (d.part g) (wslots σ) z)
    (reserve : BigJoin r.part r.locs d.x) (hi : i ∈ σ.threads)
    (full : (d.pt i).1.2.val l = some (ACell.full Q t₀))
    {U : RA.View A} (b : PoolBears σ vs d l U ∨ r.Bears l U) : U ≤ vs.view i := by
  let v : WSlot A → RA.View A
    | .thr j => vs.view j
    | .lock k => vs.lock k
    | _ => U
  have eq := WholeToken.visible_iff prod (thr_mem_wslots.2 hi) full v 0 U
  suffices h : ∃ j ∈ wslots σ, (d.part g j).1.2.val l ≠ none ∧ 0 ≤ (v j).ts l ∧ U ≤ v j from
    (eq.2 h).2
  rcases b with (⟨j, hj, s, le⟩ | ⟨k, hk, s, le⟩) | ⟨a, h, live, s, _⟩
  · exact ⟨.thr j, thr_mem_wslots.2 hj, s, Nat.zero_le _, le⟩
  · exact ⟨.lock k, lock_mem_wslots.2 hk, s, Nat.zero_le _, le⟩
  · obtain ⟨rest, _, split⟩ := reserve.take live.1
    exact ⟨.ext, ext_mem_wslots, (share_join split l).2 (.inl s), Nat.zero_le _, le_rfl⟩

/-- Extract the physical history from the chosen reserve decomposition. -/
private theorem registered (prod : BigJoin (d.part g) (wslots σ) z)
    (valid : r.Valid semR app d.x z.1) (hi : i ∈ σ.threads)
    (full : (d.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, z.1.1.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ r.Has l h := by
  obtain ⟨parts, atOk, absent⟩ := valid
  obtain ⟨rest, _, split⟩ := prod.take (thr_mem_wslots.2 hi)
  have cell := acell_full_sub (Sub.trans ⟨_, join_acell_erase full⟩ ⟨rest, join_comm split⟩)
  have live : l ∈ r.locs := by
    by_contra ne
    rw [absent l ne] at cell
    cases cell
  obtain ⟨Q', h, ρ, atok, eq⟩ := atOk l live
  have ts := congrArg ACell.t0 (Option.some.inj (eq.symm.trans cell))
  obtain ⟨_, _, j⟩ := parts.take live
  obtain ⟨_, _, k⟩ := prod.take ext_mem_wslots
  have sub : Sub (hpt Fam Fml l h) (r.part l) := ⟨_, join_comm atok.join⟩
  refine ⟨h, ?_, ts, atok.chain, live, hpt_sub sub⟩
  exact hpt_sub (Sub.trans (Sub.trans sub ⟨_, join_comm j⟩) ⟨_, join_comm k⟩)

/-- A whole-cell thread already sees every timestamp and every coordinate
of every publication in the physical history. -/
theorem visible_of_parts (prod : BigJoin (d.part g) (wslots σ) z)
    (valid : r.Valid semR app d.x z.1) (cov : Covered σ vs d r) (hi : i ∈ σ.threads)
    (full : (d.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, z.1.1.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ Visible l h (vs.view i) := by
  obtain ⟨h, mem, ts, hc, live⟩ := registered prod valid hi full
  refine ⟨h, mem, ts, hc, fun t e msg => ?_⟩
  obtain ⟨self, b⟩ := cov l h live t e msg
  have le := owner prod valid.1 hi full b
  exact ⟨self.trans (le l), le⟩

end AnySignature

theorem full_visible (fit : Fits semR app Qm Spm g w)
    (cov : Covered w.cfg.1 w.cfg.2 w.data w.reserve) (hi : i ∈ w.cfg.1.threads)
    (full : (w.data.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, w.mem.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ Visible l h (w.cfg.2.view i) := by
  rw [← fit.1.mem]
  exact visible_of_parts fit.1.prod fit.2 cov hi full

/-- (RA-V) for any live thread after any number of compatible steps from
a world without atomic cells. No final visibility premise. -/
theorem reachable_visible (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (run : Machine.Chain (Edge semR app Qm Spm g) w B w') (hi : i ∈ w'.cfg.1.threads)
    (full : (w'.data.pt i).1.2.val l = some (ACell.full Q t₀)) :
    ∃ h, w'.mem.val l = some ⟨h⟩ ∧ h.firstTs = t₀ ∧ h.Chain ∧ Visible l h (w'.cfg.2.view i) := by
  obtain ⟨fw, _, cov⟩ := chain run fit (empty fit cells)
  exact full_visible fw cov hi full

/-- The failing CAS branch at a reached whole token is exactly a mismatch
against the last value, with no change to memory or view. -/
theorem mismatch_iff (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (run : Machine.Chain (Edge semR app Qm Spm g) w B w') (hi : i ∈ w'.cfg.1.threads)
    (full : (w'.data.pt i).1.2.val l = some (ACell.full Q t₀))
    {h : Hist A} (mem : w'.mem.val l = some ⟨h⟩) {a b x : Val A} :
    CASOutcomes.Step l a b (w'.cfg.2.view i) w'.mem (.inl x) V m' ↔
      h.lastVal ≠ a ∧ x = h.lastVal ∧ V = w'.cfg.2.view i ∧ m' = w'.mem := by
  obtain ⟨hist, eq, _, _, vis⟩ := reachable_visible fit cells run hi full
  cases Option.some.inj (eq.symm.trans mem)
  obtain ⟨ts, pub⟩ := vis _ _ (h.reads_last 0).1
  exact CASDiscard.current_iff mem ts pub

/-- Read the full cell from a framed occurrence of the logical token. -/
theorem full_of_token {p q : APart A Fam Fml} (tok : q ∈ atTok Fml 1 l Q V) (sub : Sub q p) :
    ∃ t, p.1.2.val l = some (ACell.full Q t) := by
  obtain ⟨c, frac, fam, _, rfl⟩ := tok
  have eq : c = ACell.full Q c.t0 := ACell.ext frac fam rfl
  rw [eq] at sub
  exact ⟨c.t0, acell_full_sub sub⟩

omit [DecidableEq A] [Infinite A] in
theorem visible_of_rename (π : FinPerm A) {m : Mem A} {l : A} {V : RA.View A} {hist : Hist A}
    (e : (π • m).val (π l) = some ⟨hist⟩) (vis : Visible (π l) hist (π • V)) :
    ∃ h, m.val l = some ⟨h⟩ ∧ Visible l h V := by
  rw [FMap.smul_val, FinPerm.inv_apply_self] at e
  cases eh : m.val l with
  | none => rw [eh] at e; cases e
  | some c =>
    rw [eh] at e
    have ec : π • c.val = hist := congrArg Excl.val (Option.some.inj e)
    rw [← ec] at vis
    refine ⟨c.val, rfl, fun t b hb => ?_⟩
    have msg : (π • c.val).msg t = some (π • b) := by rw [Hist.smul_msg, hb]; rfl
    obtain ⟨ts, le⟩ := vis _ _ msg
    rw [RA.View.smul_ts_apply] at ts
    refine ⟨ts, fun a => ?_⟩
    have lt : (π • b.2).ts (π a) ≤ (π • V).ts (π a) := le (π a)
    simpa only [RA.View.smul_ts_apply] using lt

/-- Pull the physical assertion back through the outcome binder. -/
private theorem unrename {y : A} {U : RA.View A} {hist : Hist A} {B' : Finset A}
    (he : Res.mk B (l, V, m) = Res.mk B' (y, U, m'))
    (e : m'.val y = some ⟨hist⟩) (vis : Visible y hist U) :
    ∃ h, m.val l = some ⟨h⟩ ∧ Visible l h V := by
  obtain ⟨π, eq, _⟩ := Res.mk_eq_mk.1 he
  have el : π l = y := congrArg Prod.fst eq
  have ev : π • V = U := congrArg (fun a => a.2.1) eq
  have em : π • m = m' := congrArg (fun a => a.2.2) eq
  rw [← em, ← el] at e
  rw [← el, ← ev] at vis
  exact visible_of_rename π e vis

/-- If the postcondition gives the caller the whole token of its result,
visibility holds for the actual returned location, view and memory, without
any renaming or fresh-step premise on the caller. -/
theorem exits_visible {u : World A Fam Fml A} {P : RPostQ A (CMem A Fam) Fml A}
    (hQ : ∀ s t, s ⊆ t → P s ⊆ P t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app P Spm g u) (cells : u.whole.1.2 = FMap.empty)
    (returns : ∀ D y U p, (y, U, p) ∈ P D → ∃ Q t, p.1.2.val y = some (ACell.full Q t))
    (run : RPoolExitsV (Atomic.mach A) u.cfg u.mem B l V m') :
    ∃ h, m'.val l = some ⟨h⟩ ∧ Visible l h V := by
  obtain ⟨B', y, w, path, _, post, eq⟩ := exits hQ hSp fit run
  obtain ⟨Q, t, full⟩ := returns _ _ _ _ post
  obtain ⟨h, mem, _, _, vis⟩ := reachable_visible fit cells path (St.main_mem_threads _) full
  exact unrename eq mem vis

end SSA.AtomicVisibility.Proofs
