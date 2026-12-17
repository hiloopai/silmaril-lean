module

public import Silmaril.SSA.AtomicVisibility.Guarded.Defs
public import Silmaril.Proofs.SSA.AtomicVisibility.Runs
public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Unlock

public section

namespace SSA.AtomicVisibility.Guarded.Proofs

open AtomicVisibility.Proofs Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D : Finset A} {g z : APart A Fam Fml} {σ : St A (gsigW A Fam) X}
  {vs : Views A} {m m' : Mem A} {d : WData A (gsigW A Fam) (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml}

variable {w w' : State A Fam Fml X} {cfg cfg' : St A (gsigW A Fam) X × Views A}
  {B : Finset A} {V : RA.View A}

/-- Initialize from local safety beside an idle frame. No view premise
about atomic messages is needed if there are no live atomic cells. -/
theorem init (qf lf : A → Fml) {c : Tree (thrSigF A Fml (gsigW A Fam)).R X}
    {p : APart A Fam Fml} (safe : ASafeW semR app Qm Spm D V c p)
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
    (h : AGoodW semR app Qm Spm g D cfg.1 cfg.2 m d z)
    (valid : r.Valid semR app d.x z.1) (hs : RPoolStep (machW A Fam) cfg m B cfg' m')
    (fresh : Disjoint B D) :
    Successor (atExtW semR app) semR app Qm Spm g z D cfg.1 cfg.2 d r cfg'.1 cfg'.2 m' := by
  cases hs with
  | @base σ vs i k v κ m m' B b V' ht ha _ _ =>
    rcases k with k | γ
    · have raw : (Atomic.mach A).ActStep ⟨k, (v, vs.view i)⟩ m B (b, V') m' := ha
      refine step_base hQ hSp h valid ht ha fresh (fun _ => rfl) rfl
        (Atomic.view_le _ _ _ _ _ _ _ _ raw) ?_ ?_ ?_
      · exact fun hk => Accounting.Proofs.ordinary (Option.map_eq_none_iff.1 hk) raw
      · intro zm' hs
        exact (ActStep.ofC (a := ⟨k, (v, vs.view i)⟩) hs).1
      · intro C G Gx K hk j k' hV hv hc
        obtain ⟨c, ec, rfl⟩ := Option.map_eq_some_iff.1 hk
        rw [← h.mem] at raw
        exact extra ec valid j k' h.zD hV hv hc _ _ _ _ raw fresh
    · obtain ⟨_, ev, em, _⟩ :=
        (ghostMach_actStep_ghost stW_w1 (Atomic.mach A) (eraseW Fam) (heapW A Fam)).1 ha
      refine step_base hQ hSp h valid ht ha fresh (fun _ => rfl) rfl (le_of_eq ev.symm)
        (fun _ => em ▸ Finset.subset_union_left) ?_ ?_
      · intro zm' hs
        exact congrArg Prod.snd
          ((ghostMach_actStep_ghost stW_w1 (machC A Fam) (fun x => eraseW Fam x.1) (heapW A Fam)).1 hs).2.2.1
      · intro C G Gx K hk
        cases hk
  | fork ht _ _ _ => exact step_fork hQ hSp h valid ht (Finset.disjoint_singleton_left.1 fresh)
  | join ht hr => exact step_join hQ hSp h valid ht hr
  | detach ht hr => exact step_detach hQ hSp h valid ht hr
  | newlock ht _ _ _ => exact step_newlock hQ hSp h valid ht (Finset.disjoint_singleton_left.1 fresh)
  | acquire ht hl => exact step_acquire hQ hSp h valid ht hl
  | release ht hl => exact step_release hQ hSp h valid ht hl
  | destroy ht hl => exact step_destroy hQ hSp h valid ht hl

/-- Every step fresh for the known names admits a compatible successor,
for the given decomposition and the exact resulting pool and memory. -/
theorem step (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (hs : RPoolStep (machW A Fam) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Linked semR app Qm Spm g w B u ∧ u.cfg = cfg' ∧ u.mem = m' := by
  obtain ⟨D', d', z', r', known, good, valid, retained, flow, _⟩ := successor hQ hSp fit.1 fit.2 hs fresh
  exact ⟨⟨cfg', m', D', d', z', r'⟩, ⟨hs, fresh, known, ⟨good, valid⟩, retained, flow⟩, rfl, rfl⟩

/-- Every finite raw run admits a compatible chain from the given world.
Freshen steps as necessary. The endpoint is a finite permutation of the
given pool (including all views) and memory. -/
theorem reaches (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (run : RPoolReaches (machW A Fam) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : State A Fam Fml X), Machine.Chain (Linked semR app Qm Spm g) w B u ∧
      u.cfg = π • cfg' ∧ u.mem = π • m' := by
  refine fresh_chain machW_equivariant Accounting.Assignment.cfg Accounting.Assignment.mem
    Accounting.Assignment.known (Fits semR app Qm Spm g)
    (Linked semR app Qm Spm g) ?_ fit run
  intro v B c' n fv hs hd
  obtain ⟨u, e, ec, em⟩ := step hQ hSp fv hs hd
  exact ⟨u, e, e.2.2.2.1, ec, em⟩

private theorem chain (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (fit : Fits semR app Qm Spm g w) (past : Accounting.Proofs.Past semR app w) :
    Fits semR app Qm Spm g w' ∧ Accounting.Proofs.Past semR app w' := by
  induction path with
  | refl => exact ⟨fit, past⟩
  | step link _ ih =>
    obtain ⟨_, _, more, fit', keep, flow⟩ := link
    exact ih fit' (Accounting.Proofs.advance (Wx := atExtW semR app) fit fit' more keep flow past)

variable {l : A} {i : Thr A} {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {p : APart A Fam Fml}

theorem unlock (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i))
    (pre : p ∈ vstar (atTok Fml q l Q) J (w'.cfg.2.view i)) :
    CASWinners.MustWrite l (.num 1) (.num 0) (w'.cfg.2.view i) w'.mem := by
  obtain ⟨f, past⟩ := chain path fit (Accounting.Proofs.empty cells)
  refine Accounting.Proofs.unlock_of_past (Wx := atExtW semR app) f f.1.mem past ?_ L mono ex hi sub pre
  -- The same extraction as CASWinners.owns_of_good for the larger signature.
  obtain ⟨_, rest, jt⟩ := f.1.prod.take (thr_mem_wslots.2 hi)
  obtain ⟨_, _, jx⟩ := rest.take (i := WSlot.ext) (by simp)
  obtain ⟨_, jf⟩ := sub
  obtain ⟨_, h, j⟩ := join_assoc (join_comm jf) jt
  obtain ⟨_, _, k⟩ := join_assoc jx (join_comm h)
  exact ⟨_, _, _, _, _, pre, f.1.ext, k, j, f.1.mem⟩

end SSA.AtomicVisibility.Guarded.Proofs
