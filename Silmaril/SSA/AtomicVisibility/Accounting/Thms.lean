module

public import Silmaril.SSA.AtomicVisibility.Accounting.Defs
import Silmaril.Proofs.SSA.AtomicVisibility.Runs

/-! Strengthening of the pool simulation for Neel Krishnaswami's
*ssa-v2*, concurrent `ra/cas.md` §7.1. -/

public section

namespace SSA.AtomicVisibility.Accounting

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D B : Finset A} {g z : APart A Fam Fml} {V : RA.View A} {m' : Mem A}
  {w w' : World A Fam Fml X} {cfg' : St A (Atomic.asig A) X × Views A}

/-- Use the prior visibility and other pool results on exactly this chain. -/
theorem forget (path : Machine.Chain (Linked semR app Qm Spm g) w B w') :
    Machine.Chain (Edge semR app Qm Spm g) w B w' :=
  AtomicVisibility.Proofs.forget_linked path

/-- Every step fresh for the known names admits a compatible successor,
for the given decomposition and the exact resulting pool and memory. -/
theorem step (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (hs : RPoolStep (Atomic.mach A) w.cfg w.mem B cfg' m')
    (fresh : Disjoint B w.known) :
    ∃ u, Linked semR app Qm Spm g w B u ∧ u.cfg = cfg' ∧ u.mem = m' :=
  AtomicVisibility.Proofs.linked_step hQ hSp fit hs fresh

/-- Every finite raw run admits a compatible chain from the given world.
Freshen steps as necessary. The endpoint is a finite permutation of the
given pool (including all views) and memory. -/
theorem reaches (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (run : RPoolReaches (Atomic.mach A) w.cfg w.mem cfg' m') :
    ∃ (π : FinPerm A) (B : Finset A) (u : World A Fam Fml X),
      Machine.Chain (Linked semR app Qm Spm g) w B u ∧ u.cfg = π • cfg' ∧ u.mem = π • m' :=
  AtomicVisibility.Proofs.linked_reaches hQ hSp fit run

/-- For a terminating run the renamed chain even preserves the original
outcome modulo the pool's fresh-name binder. -/
theorem exits (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) {x : X}
    (run : RPoolExitsV (Atomic.mach A) w.cfg w.mem B x V m') :
    ∃ B' y u, Machine.Chain (Linked semR app Qm Spm g) w B' u ∧ u.cfg.1.Done y ∧
      (y, u.cfg.2.view Thr.main, u.data.pt Thr.main) ∈ Qm u.known ∧
      Res.mk B (x, V, m') = Res.mk B' (y, u.cfg.2.view Thr.main, u.mem) :=
  AtomicVisibility.Proofs.linked_exits hQ hSp fit run

end SSA.AtomicVisibility.Accounting
