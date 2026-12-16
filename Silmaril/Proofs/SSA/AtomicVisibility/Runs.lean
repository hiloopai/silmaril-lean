module

public import Silmaril.Proofs.SSA.AtomicVisibility.Threads
public import Silmaril.Proofs.SSA.AtomicVisibility.Locks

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

/-- With no atomic cells the reserve contains no location. -/
theorem empty (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty) :
    Covered w.cfg.1 w.cfg.2 w.data w.reserve := by
  intro l h live
  obtain ⟨Q, h₀, ρ, _, e⟩ := fit.2.2.1 l live.1
  rw [cells, FMap.val_empty] at e
  cases e

/-- Initialize from local safety beside an idle frame. No view premise
about atomic messages is needed if there are no live atomic cells. -/
theorem init (qf lf : A → Fml) {c : Tree (thrSigF A Fml (Atomic.asig A)).R X}
    {p : APart A Fam Fml} (safe : Protocols.ASafe semR app Qm Spm D V c p)
    (join : Join p g z) (cells : z.1.2 = FMap.empty) (handles : z.2.1 = FMap.empty)
    (locks : z.2.2.1 = FMap.empty) (names : supp (𝔸 := A) z ⊆ D) :
    Fits semR app Qm Spm g (initial qf lf D V c p z) := by
  refine ⟨Good.init qf lf safe (atInv_emp cells) (join_comm (join_emp g)) join handles locks names,
    BigJoin.empty, fun l hl => (Finset.notMem_empty l hl).elim, ?_⟩
  intro l _
  change z.1.2.val l = none
  rw [cells, FMap.val_empty]

private theorem successor (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t)
    (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (h : Protocols.AGood semR app Qm Spm g D cfg.1 cfg.2 m d z)
    (valid : r.Valid semR app d.x z.1) (hs : RPoolStep (Atomic.mach A) cfg m B cfg' m')
    (fresh : Disjoint B D) :
    Successor (Protocols.atExt semR app) semR app Qm Spm g z D cfg.1 cfg.2 d r cfg'.1 cfg'.2 m' := by
  cases hs with
  | base ht ha _ _ =>
    refine step_base hQ hSp h valid ht ha fresh (fun _ => rfl) rfl
      (Atomic.view_le _ _ _ _ _ _ _ _ ha) (fun hk => Accounting.Proofs.ordinary hk ha)
      (fun _ hs => (ActStep.ofC hs).1) ?_
    intro C G Gx K hk j k hV hv hc
    rw [← h.mem] at ha
    exact extra hk valid j k h.zD hV hv hc _ _ _ _ ha fresh
  | fork ht _ _ _ => exact step_fork hQ hSp h valid ht (Finset.disjoint_singleton_left.1 fresh)
  | join ht hr => exact step_join hQ hSp h valid ht hr
  | detach ht hr => exact step_detach hQ hSp h valid ht hr
  | newlock ht _ _ _ => exact step_newlock hQ hSp h valid ht (Finset.disjoint_singleton_left.1 fresh)
  | acquire ht hl => exact step_acquire hQ hSp h valid ht hl
  | release ht hl => exact step_release hQ hSp h valid ht hl
  | destroy ht hl => exact step_destroy hQ hSp h valid ht hl

/-- Every step fresh for the known names admits a compatible successor,
for the given decomposition and the exact resulting pool and memory. -/
theorem linked_step (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (hs : RPoolStep (Atomic.mach A) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Accounting.Linked semR app Qm Spm g w B u ∧ u.cfg = cfg' ∧ u.mem = m' := by
  obtain ⟨D', d', z', r', known, good, valid, retained, flow, move⟩ := successor hQ hSp fit.1 fit.2 hs fresh
  exact ⟨⟨cfg', m', D', d', z', r'⟩, ⟨⟨hs, fresh, known, ⟨good, valid⟩, move⟩, retained, flow⟩, rfl, rfl⟩

theorem step (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (hs : RPoolStep (Atomic.mach A) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Edge semR app Qm Spm g w B u ∧ u.cfg = cfg' ∧ u.mem = m' := by
  obtain ⟨u, e, ec, em⟩ := linked_step hQ hSp fit hs fresh
  exact ⟨u, e.1, ec, em⟩

/-- Forget the extra resource accounting without changing any endpoints or names. -/
theorem forget_linked (path : Machine.Chain (Accounting.Linked semR app Qm Spm g) w B w') :
    Machine.Chain (Edge semR app Qm Spm g) w B w' := by
  induction path with
  | refl => exact .refl _
  | step e _ ih => exact .step e.1 ih

/-- Along every compatible chain, the world fits, the names grow, and
each live message retains a positive share at a sufficient view. -/
theorem chain (run : Machine.Chain (Edge semR app Qm Spm g) w B w')
    (fit : Fits semR app Qm Spm g w) (cov : Covered w.cfg.1 w.cfg.2 w.data w.reserve) :
    Fits semR app Qm Spm g w' ∧ w.known ⊆ w'.known ∧
      Covered w'.cfg.1 w'.cfg.2 w'.data w'.reserve := by
  induction run with
  | refl => exact ⟨fit, subset_rfl, cov⟩
  | step hs _ ih =>
    obtain ⟨_, _, sub, fit', move⟩ := hs
    obtain ⟨fit'', sub', cov'⟩ := ih fit' (transport cov move)
    exact ⟨fit'', sub.trans sub', cov'⟩

section

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {cfg cfg' : St A S X × Views A}

/-- Freshen only the newly bound names, fixing the entire source
configuration. This uses Krishnaswami's argument in `RPoolExitsV.chain`. -/
private theorem avoid (eqv : M.Equivariant) (hs : RPoolStep M cfg m B cfg' m') (D : Finset A) :
    ∃ π : FinPerm A, RPoolStep M cfg m (B.map π.toEmbedding) (π • cfg') (π • m') ∧
      Disjoint (B.map π.toEmbedding) D := by
  obtain ⟨π, fixes, hd⟩ := exists_fresh_swap B (D ∪ supp cfg.1 ∪ supp cfg.2 ∪ supp m)
  have fix : ∀ b, b ∉ B → b ∈ D ∪ supp cfg.1 ∪ supp cfg.2 ∪ supp m → π b = b :=
    fun b out mem => fixes b out (fun hb => Finset.disjoint_left.1 hd hb mem)
  have st : π • cfg.1 = cfg.1 := smul_eq_of_fixes_supp fun b hb =>
    fix b (fun h => Finset.disjoint_left.1 hs.disjoint_st h hb) (by simp [hb])
  have views : π • cfg.2 = cfg.2 := smul_eq_of_fixes_supp fun b hb =>
    fix b (fun h => Finset.disjoint_left.1 hs.disjoint_views h hb) (by simp [hb])
  have mem : π • m = m := smul_eq_of_fixes_supp fun b hb =>
    fix b (fun h => Finset.disjoint_left.1 hs.disjoint_mem h hb) (by simp [hb])
  have hs' := hs.smul eqv π
  rw [show π • cfg = cfg from Prod.ext st views, mem] at hs'
  exact ⟨π, hs', hd.mono_right fun b hb => by simp [hb]⟩

theorem fresh_chain {Y : Type} (eqv : M.Equivariant)
    (config : Y → St A S X × Views A) (mem : Y → Mem A) (known : Y → Finset A)
    (ok : Y → Prop) (link : Y → Finset A → Y → Prop)
    (next : ∀ {v B c' n}, ok v → RPoolStep M (config v) (mem v) B c' n → Disjoint B (known v) →
      ∃ u, link v B u ∧ ok u ∧ config u = c' ∧ mem u = n)
    {w : Y} (fit : ok w) (run : RPoolReaches M (config w) (mem w) cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : Y), Machine.Chain link w B u ∧
      config u = π • cfg' ∧ mem u = π • m' := by
  suffices aux : ∀ {a b : St A S X × Views A} {m n : Mem A},
      RPoolReaches M a m b n → ∀ (π : FinPerm A) (v : Y),
      ok v → config v = π • a → mem v = π • m →
      ∃ (ρ : FinPerm A) (B : Finset A) (u : Y), Machine.Chain link v B u ∧
        config u = ρ • b ∧ mem u = ρ • n from aux run 1 w fit (one_smul _ _).symm (one_smul _ _).symm
  intro a b m n path
  induction path with
  | refl => exact fun π v _ ec em => ⟨π, ∅, v, .refl _, ec, em⟩
  | step hs _ ih =>
    intro π v fv ec em
    obtain ⟨τ, hr, hd⟩ := avoid eqv (hs.smul eqv π) (known v)
    rw [← ec, ← em, ← mul_smul, ← mul_smul] at hr
    obtain ⟨u, edge, fu, eu, en⟩ := next fv hr hd
    obtain ⟨ρ, B, u', tail, h₁, h₂⟩ := ih (τ * π) u fu eu en
    exact ⟨ρ, _, u', .step edge tail, h₁, h₂⟩

end

/-- Every finite raw run admits a compatible chain from the given world.
Freshen steps as necessary. The endpoint is a finite permutation of the
given pool (including all views) and memory. -/
theorem linked_reaches (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (run : RPoolReaches (Atomic.mach A) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : World A Fam Fml X),
      Machine.Chain (Accounting.Linked semR app Qm Spm g) w B u ∧
      u.cfg = π • cfg' ∧ u.mem = π • m' := by
  refine fresh_chain Atomic.equivariant World.cfg World.mem World.known (Fits semR app Qm Spm g)
    (Accounting.Linked semR app Qm Spm g) ?_ fit run
  intro v B c' n fv hs hd
  obtain ⟨u, e, ec, em⟩ := linked_step hQ hSp fv hs hd
  exact ⟨u, e, e.1.2.2.2.1, ec, em⟩

theorem reaches (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (run : RPoolReaches (Atomic.mach A) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : World A Fam Fml X), Machine.Chain (Edge semR app Qm Spm g) w B u ∧
      u.cfg = π • cfg' ∧ u.mem = π • m' := by
  obtain ⟨π, B, u, path, ec, em⟩ := linked_reaches hQ hSp fit run
  exact ⟨π, B, u, forget_linked path, ec, em⟩

/-- For a terminating run the renamed chain even preserves the original
outcome modulo the pool's fresh-name binder. -/
theorem linked_exits (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) {x : X}
    (run : RPoolExitsV (Atomic.mach A) w.cfg w.mem B x V m') :
    ∃ B' y u, Machine.Chain (Accounting.Linked semR app Qm Spm g) w B' u ∧ u.cfg.1.Done y ∧
      (y, u.cfg.2.view Thr.main, u.data.pt Thr.main) ∈ Qm u.known ∧
      Res.mk B (x, V, m') = Res.mk B' (y, u.cfg.2.view Thr.main, u.mem) := by
  obtain ⟨B', y, _, _, u, path, ⟨fu, rfl, rfl⟩, done, eq⟩ := RPoolExitsV.chain Atomic.equivariant
    (fun c m u => Fits semR app Qm Spm g u ∧ u.cfg = c ∧ u.mem = m)
    World.known (Accounting.Linked semR app Qm Spm g)
    (fun c m u B c' m' ok hs fresh => by
      obtain ⟨fu, rfl, rfl⟩ := ok
      obtain ⟨u', e, ec, em⟩ := linked_step hQ hSp fu hs fresh
      exact ⟨u', e, e.1.2.2.2.1, ec, em⟩)
    run (a := w) ⟨fit, rfl, rfl⟩
  exact ⟨B', y, u, path, done, (fu.1.done done).1, eq⟩

theorem exits (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) {x : X}
    (run : RPoolExitsV (Atomic.mach A) w.cfg w.mem B x V m') :
    ∃ B' y u, Machine.Chain (Edge semR app Qm Spm g) w B' u ∧ u.cfg.1.Done y ∧
      (y, u.cfg.2.view Thr.main, u.data.pt Thr.main) ∈ Qm u.known ∧
      Res.mk B (x, V, m') = Res.mk B' (y, u.cfg.2.view Thr.main, u.mem) := by
  obtain ⟨B', y, u, path, rest⟩ := linked_exits hQ hSp fit run
  exact ⟨B', y, u, forget_linked path, rest⟩

/-- Erase the annotation of a completed chain, keeping even the bound names. -/
theorem to_exits {x : X} (run : Machine.Chain (Edge semR app Qm Spm g) w B w')
    (done : w'.cfg.1.Done x) :
    RPoolExitsV (Atomic.mach A) w.cfg w.mem B x (w'.cfg.2.view Thr.main) w'.mem := by
  induction run with
  | refl => exact .done done
  | step e _ ih => exact .step e.1 (ih done)

end SSA.AtomicVisibility.Proofs
