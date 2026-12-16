module

public import Silmaril.SSA.AtomicVisibility.Guarded.Defs
public import Silmaril.SSA.CASWinners.Ownership.Thms
import Silmaril.Proofs.SSA.AtomicVisibility.Guarded

/-! The §7.1 result for Neel Krishnaswami's *ssa-v2* pool with
ghost actions. The signature embeds CAS with unchanged outcomes. -/

public section

namespace SSA.AtomicVisibility.Guarded

open Nom SepAlg RAV RAV.Atomic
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
    Fits semR app Qm Spm g (initial qf lf D V c p z) :=
  Proofs.init qf lf safe join cells handles locks names

/-- Every step fresh for the known names admits a compatible successor,
for the given decomposition and the exact resulting pool and memory. -/
theorem step (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (hs : RPoolStep (machW A Fam) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Linked semR app Qm Spm g w B u ∧ u.cfg = cfg' ∧ u.mem = m' :=
  Proofs.step hQ hSp fit hs fresh

/-- Every finite raw run admits a compatible chain from the given world.
Freshen steps as necessary. The endpoint is a finite permutation of the
given pool (including all views) and memory. -/
theorem reaches (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (run : RPoolReaches (machW A Fam) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : State A Fam Fml X), Machine.Chain (Linked semR app Qm Spm g) w B u ∧
      u.cfg = π • cfg' ∧ u.mem = π • m' :=
  Proofs.reaches hQ hSp fit run

variable {l : A} {i : Thr A} {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {p : APart A Fam Fml}

/-- No assumption that the program is ghost-free. The guarded machine's
CAS at `.inl (.inr .cas)` is definitionally the step in `MustWrite`. -/
theorem unlock (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i))
    (pre : p ∈ vstar (atTok Fml q l Q) J (w'.cfg.2.view i)) :
    CASWinners.MustWrite l (.num 1) (.num 0) (w'.cfg.2.view i) w'.mem :=
  Proofs.unlock fit cells path L mono ex hi sub pre

end SSA.AtomicVisibility.Guarded
