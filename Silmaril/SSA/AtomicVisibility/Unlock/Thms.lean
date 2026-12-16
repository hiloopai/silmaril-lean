module

public import Silmaril.SSA.AtomicVisibility.Runs.Thms
public import Silmaril.SSA.AtomicVisibility.Accounting.Thms
public import Silmaril.SSA.CASWinners.Ownership.Thms
import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Unlock

/-!
# Fractional CAS unlock in Neel Krishnaswami's *ssa-v2*

New proof of the machine remark in concurrent `ra/cas.md` §7.1.
See `NOTICES/KrishnaswamiSSA` and the
[proof index](../../../../docs/ssa/ssa-v2/comparisons/guard-transfer.md).
-/

public section

namespace SSA.AtomicVisibility

open Accounting
open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {g : APart A Fam Fml} {w w' : World A Fam Fml X}
  {l : A} {t : ℕ} {h : Hist A} {ρ : APart A Fam Fml}
  {B : Finset A} {i : Thr A} {Q : Fam} {n : ℕ} {v : Val A} {U : RA.View A}
  {J : VAssn A Fam Fml} {q : ℚ} {p : APart A Fam Fml}

/-- Every historical message of a live protocol has a semantic witness
at its own publication view, compatible with the whole part of each
thread at or below that timestamp. The witness need no longer be live. -/
theorem history_compatible (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (cell : w'.whole.1.2.val l = some (ACell.full Q n)) (loc : w'.mem.val l = some ⟨h⟩)
    (msg : h.msg t = some (v, U)) :
    ∃ ρ ∈ semR (app Q v) U, ∀ i ∈ w'.cfg.1.threads, (w'.cfg.2.view i).ts l ≤ t →
      ∃ z, Join (w'.data.pt i) ρ z :=
  Accounting.Proofs.history_compatible fit cells path cell loc msg

/-- An exclusive guard alone forces the thread strictly past every free
timestamp of this live lock. The full cell here belongs to the **world**. -/
theorem guard_past (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (cell : w'.whole.1.2.val l = some (ACell.full Q n)) (loc : w'.mem.val l = some ⟨h⟩)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i)) (guard : p ∈ J (w'.cfg.2.view i))
    (free : h.msg t = some (.num 0, U)) : t < (w'.cfg.2.view i).ts l :=
  Accounting.Proofs.guard_past fit cells path L mono ex cell loc hi sub guard free

/-- An unlock CAS is enabled and every reply writes. Any positive
fraction beside the guard suffices, including in a larger thread part.
No successful take, single tenure, or transfer timestamp is assumed. -/
theorem unlock (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i))
    (pre : p ∈ vstar (atTok Fml q l Q) J (w'.cfg.2.view i)) :
    CASWinners.MustWrite l (.num 1) (.num 0) (w'.cfg.2.view i) w'.mem :=
  Accounting.Proofs.unlock fit cells path L mono ex hi sub pre

/-- Every finite raw run admits one compatible assignment, up to fresh
names, with forced success for **all** fractional exclusive owners.
Use `Accounting.forget` on the same chain for whole-token visibility. -/
theorem reaches_unlock (hQ : ∀ s t, s ⊆ t → Qm s ⊆ Qm t) (hSp : ∀ s t, s ⊆ t → Spm s ⊆ Spm t)
    (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    {cfg : St A (Atomic.asig A) X × Views A} {m : Mem A}
    (run : RPoolReaches (Atomic.mach A) w.cfg w.mem cfg m) :
    ∃ (π : FinPerm A) (B : Finset A) (u : World A Fam Fml X),
      u.cfg = π • cfg ∧ u.mem = π • m ∧ Machine.Chain (Linked semR app Qm Spm g) w B u ∧
      ∀ Q J, LockFam semR app Q J → semR.Mono → CASWinners.Exclusive J →
        ∀ i ∈ u.cfg.1.threads, ∀ l q p, Sub p (u.data.pt i) →
          p ∈ vstar (atTok Fml q l Q) J (u.cfg.2.view i) →
          CASWinners.MustWrite l (.num 1) (.num 0) (u.cfg.2.view i) u.mem := by
  obtain ⟨π, B, u, path, ec, em⟩ := Accounting.reaches hQ hSp fit run
  exact ⟨π, B, u, ec, em, path, fun _ _ L mono ex _ hi _ _ _ sub pre =>
    unlock fit cells path L mono ex hi sub pre⟩

end SSA.AtomicVisibility
