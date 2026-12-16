module

public import Silmaril.SSA.CASWinners.Defs
import Silmaril.Proofs.SSA.CASWinners.Steps

/-! Silmaril consequences of Neel Krishnaswami’s RA machine. -/

public section
namespace SSA.CASWinners

open RAV CASOutcomes
variable {A : Type} {h : Hist A} {w d c : Val A} {V U P : RA.View A}

/-- Moving to a larger view, for example by a join, preserves the bound. -/
theorem Past.mono {n n' : ℕ} (hp : Past h w n) (hn : n ≤ n') : Past h w n' :=
  fun t e he ne => lt_of_lt_of_le (hp t e he ne) hn

/-- Later writes of the same value preserve the bound even if unseen. -/
theorem Past.append {n n' : ℕ} (hp : Past h w n) (hn : n ≤ n') :
    Past (h.add (h.lastTs + 1) (Nat.succ_pos _) (w, P)) w n' :=
  Proofs.past_append hp hn

variable [DecidableEq A] [Infinite A] {l : A} {m m' : Mem A} {b : Val A ⊕ PUnit.{1}}

/-- The exact condition for an enabled CAS with no possible mismatch. -/
theorem mustWrite_iff (e : m.val l = some ⟨h⟩) (hc : h.Chain) :
    MustWrite l w d V m ↔ h.firstTs ≤ V.ts l ∧ h.lastVal = w ∧ Past h w (V.ts l) :=
  Proofs.mustWrite_iff e hc

/-- After a competitor changes the value, the loser acquires its publication
even if it has not seen the write, provided older mismatches are out of view. -/
theorem loser_iff (hc : h.Chain) (hp : Past h w (V.ts l)) (diff : d ≠ w)
    (e : m.val l = some ⟨h.add (h.lastTs + 1) (Nat.succ_pos _) (d, P)⟩) :
    Step l w c V m b U m' ↔ h.firstTs ≤ V.ts l ∧ b = .inl d ∧ U = V ⊔ P ∧ m' = m :=
  Proofs.loser_iff hc hp diff e

end SSA.CASWinners
