module

public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.History
public import Silmaril.SSA.CASWinners.Ownership.Thms

public section

namespace SSA.AtomicVisibility.Accounting.Proofs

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

section

variable {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A (S.withView A) (Mem A)} {MC : Machine A (S.withView A) (CMem A Fam)}
  {MB : Beside M MC} {E : XFam A S (CMem A Fam) Fml} {Wx : WExt MB E}
variable {w' : Assignment A Fam Fml X S}

theorem history_compatible_of_past (f : Aligned Wx semR app Qm Spm g w') (em : w'.whole.1.1 = w'.mem)
    (past : Past semR app w')
    (cell : w'.whole.1.2.val l = some (ACell.full Q n)) (loc : w'.mem.val l = some ⟨h⟩)
    (msg : h.msg t = some (v, U)) :
    ∃ ρ ∈ semR (app Q v) U, ∀ i ∈ w'.cfg.1.threads, (w'.cfg.2.view i).ts l ≤ t →
      ∃ z, Join (w'.data.pt i) ρ z := by
  have live : l ∈ w'.reserve.locs := by
    by_contra out
    rw [f.2.2.2 l out] at cell
    cases cell
  obtain ⟨_, h', _, ok, _⟩ := f.2.2.1 l live
  have sub : Sub (hpt Fam Fml l h') (w'.reserve.part l) := ⟨_, join_comm ok.join⟩
  have eq := hpt_sub (sub.trans (at_sub f live))
  rw [em, loc] at eq
  cases Option.some.inj eq
  obtain ⟨ρ, z, valid, part, _, bound⟩ := past l h Q n ⟨live, hpt_sub sub⟩ cell t (v, U) msg
  exact ⟨ρ, valid, fun i hi low => compatible part fun a ha u =>
    (add_le_add_left (thread_le hi low a u) _).trans (bound a ha u)⟩

theorem guard_past_of_past (f : Aligned Wx semR app Qm Spm g w') (em : w'.whole.1.1 = w'.mem)
    (past : Past semR app w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (cell : w'.whole.1.2.val l = some (ACell.full Q n)) (loc : w'.mem.val l = some ⟨h⟩)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i)) (guard : p ∈ J (w'.cfg.2.view i))
    (free : h.msg t = some (.num 0, U)) : t < (w'.cfg.2.view i).ts l := by
  by_contra ne
  obtain ⟨ρ, valid, joins⟩ := history_compatible_of_past f em past cell loc free
  obtain ⟨_, j⟩ := joins i hi (le_of_not_gt ne)
  obtain ⟨_, k⟩ := sub
  obtain ⟨_, jp, _⟩ := join_assoc k j
  have e := CASWinners.held_of_compatible L mono ex guard valid jp
  cases e

theorem unlock_of_past (f : Aligned Wx semR app Qm Spm g w') (em : w'.whole.1.1 = w'.mem)
    (past : Past semR app w') (own : CASWinners.Owns semR app Q J q l (w'.cfg.2.view i) w'.mem)
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i))
    (pre : p ∈ vstar (atTok Fml q l Q) J (w'.cfg.2.view i)) :
    CASWinners.MustWrite l (.num 1) (.num 0) (w'.cfg.2.view i) w'.mem := by
  obtain ⟨h, loc, _⟩ := CASWinners.owner_history L mono ex own
  apply (CASWinners.owner_unlock L mono ex own loc).2.2
  obtain ⟨_, b, j, ⟨c, _, fam, _, rfl⟩, guard⟩ := pre
  obtain ⟨_, _, jt⟩ := f.1.prod.take (thr_mem_wslots.2 hi)
  have tok := (Sub.trans ⟨_, join_comm j⟩ sub).trans ⟨_, join_comm jt⟩
  obtain ⟨_, ec, _⟩ := acell_sub tok
  have live : l ∈ w'.reserve.locs := by
    by_contra out
    rw [f.2.2.2 l out] at ec
    cases ec
  obtain ⟨Q', _, _, _, cell⟩ := f.2.2.1 l live
  rw [← (acell_sub_full tok cell).1, fam] at cell
  exact fun _ _ free => guard_past_of_past f em past L mono ex cell loc hi (Sub.trans ⟨_, j⟩ sub) guard free

end

theorem history_compatible (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (cell : w'.whole.1.2.val l = some (ACell.full Q n)) (loc : w'.mem.val l = some ⟨h⟩)
    (msg : h.msg t = some (v, U)) :
    ∃ ρ ∈ semR (app Q v) U, ∀ i ∈ w'.cfg.1.threads, (w'.cfg.2.view i).ts l ≤ t →
      ∃ z, Join (w'.data.pt i) ρ z := by
  obtain ⟨f, past⟩ := chain path fit (empty (w := parts w) cells)
  exact history_compatible_of_past (Wx := Protocols.atExt semR app) (w' := parts w') f f.1.mem
    past cell loc msg

theorem guard_past (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (cell : w'.whole.1.2.val l = some (ACell.full Q n)) (loc : w'.mem.val l = some ⟨h⟩)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i)) (guard : p ∈ J (w'.cfg.2.view i))
    (free : h.msg t = some (.num 0, U)) : t < (w'.cfg.2.view i).ts l := by
  obtain ⟨f, past⟩ := chain path fit (empty (w := parts w) cells)
  exact guard_past_of_past (Wx := Protocols.atExt semR app) (w' := parts w') f f.1.mem
    past L mono ex cell loc hi sub guard free

theorem unlock (fit : Fits semR app Qm Spm g w) (cells : w.whole.1.2 = FMap.empty)
    (path : Machine.Chain (Linked semR app Qm Spm g) w B w')
    (L : LockFam semR app Q J) (mono : semR.Mono) (ex : CASWinners.Exclusive J)
    (hi : i ∈ w'.cfg.1.threads) (sub : Sub p (w'.data.pt i))
    (pre : p ∈ vstar (atTok Fml q l Q) J (w'.cfg.2.view i)) :
    CASWinners.MustWrite l (.num 1) (.num 0) (w'.cfg.2.view i) w'.mem := by
  obtain ⟨f, past⟩ := chain path fit (empty (w := parts w) cells)
  exact unlock_of_past (Wx := Protocols.atExt semR app) (w' := parts w') f f.1.mem
    past (CASWinners.owns_of_good f.1 hi sub pre) L mono ex hi sub pre

end SSA.AtomicVisibility.Accounting.Proofs
