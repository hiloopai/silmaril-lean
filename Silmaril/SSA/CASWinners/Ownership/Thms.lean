module

public import Silmaril.SSA.CASWinners.Ownership.Defs

import Silmaril.Proofs.SSA.CASWinners.Ownership

public section
namespace SSA.CASWinners

open Nom RAV RAV.Atomic SepAlg CASOutcomes
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {l : A} {V U : RA.View A} {h : Hist A} {m : Mem A}

/-- Obtain the local hypothesis from the full RA world. The holder may
have any additional frame, and the pool may have other threads. -/
theorem owns_of_good {X : Type} [Nominal A X]
    {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
    {g z p : APart A Fam Fml} {D : Finset A} {σ : St A (Atomic.asig A) X}
    {vs : Views A} {d : WData A (Atomic.asig A) (CMem A Fam) Fml X} {i : Thr A}
    (good : Protocols.AGood sem app Qm Spm g D σ vs m d z) (hi : i ∈ σ.threads)
    (sub : Sub p (d.pt i)) (pre : p ∈ vstar (atTok Fml q l Q) J (vs.view i)) :
    Owns sem app Q J q l (vs.view i) m :=
  Proofs.owns_of_good good hi sub pre

/-- A deposit compatible with an owner has value 1. The two views may differ. -/
theorem held_of_compatible (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {r s p : APart A Fam Fml} {v : Val A} (own : r ∈ J V)
    (dep : s ∈ sem (app Q v) U) (j : Join r s p) : v = .num 1 :=
  Proofs.held_of_compatible L mono ex own dep j

/-- G6 and a token beside an exclusive resource imply an initialized chain,
a held last entry, and only bits in the whole history. -/
theorem owner_history (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V m) :
    ∃ h : Hist A, m.val l = some ⟨h⟩ ∧ h.Chain ∧ h.firstTs ≤ V.ts l ∧ h.lastVal = .num 1 ∧
      ∀ t e, h.msg t = some e → e.1 = .num 0 ∨ e.1 = .num 1 :=
  Proofs.owner_history L mono ex own

/-- An exclusive owner always has a successful unlock step. It has *only*
successful steps exactly when its view is strictly past every free entry. -/
theorem owner_unlock (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V m) (loc : m.val l = some ⟨h⟩) :
    (∃ U m', Step l (.num 1) (.num 0) V m (.inr .unit) U m') ∧
    (MustWrite l (.num 1) (.num 0) V m ↔ ∀ t P, h.msg t = some (.num 0, P) → t < V.ts l) :=
  Proofs.owner_unlock L mono ex own loc

/-- Any number of deposits coexisting with ownership preserve the cutoff. -/
theorem kept_past (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {H : Hist A} {n : ℕ} (suffix : Kept sem app Q J h H) (hp : Past h (.num 1) n) :
    Past H (.num 1) n :=
  Proofs.kept_past L mono ex suffix hp

/-- A successful acquisition establishes the cutoff. It survives compatible
writes and transfer to any holder whose view carries the acquisition time. -/
theorem unlock_after_take (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {m₀ m₁ : Mem A} {H : Hist A} {W : RA.View A}
    (e : m₀.val l = some ⟨h⟩) (hc : h.Chain)
    (take : Step l (.num 0) (.num 1) W m₀ (.inr .unit) U m₁)
    (carry : U.ts l ≤ V.ts l) (own : Owns sem app Q J q l V m) (now : m.val l = some ⟨H⟩)
    (kept : ∀ h₁, m₁.val l = some ⟨h₁⟩ → Kept sem app Q J h₁ H) :
    MustWrite l (.num 1) (.num 0) V m :=
  Proofs.unlock_after_take L mono ex e hc take carry own now kept

end SSA.CASWinners
