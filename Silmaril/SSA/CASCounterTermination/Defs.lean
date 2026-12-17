module

public import Silmaril.SSA.KrishnaswamiCASUse.RA.Atomic.InstCounter.Thms

/-! Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ra/cas.md` §§7.3, 7.5
at 23870e57. Silmaril's exact postcondition for the closed program. -/

@[expose] public section
namespace SSA.CASCounterTermination

open Nom RAV
variable {A : Type} [DecidableEq A]

/-- The messages of a fresh counter after `k` increments from view `V`.
Each write publishes the original view updated at the counter only. -/
def history (V : RA.View A) (l : A) (t : ℕ) (ht : 0 < t) : ℕ → Hist A
  | 0 => Hist.one t ht (.num 0, V.set l t)
  | k + 1 => (history V l t ht k).add (t + k + 1) (Nat.succ_pos _)
      (.num (k + 1), V.set l (t + k + 1))

variable [Infinite A]

/-- The original two sequential increments, with formulas forgotten. -/
noncomputable abbrev program (A : Type) : Tree (thrSig A (Atomic.asig A)).R (Val A) :=
  Tree.forget (Atomic.counterUse (𝔸 := A) (Atomic.CASUse.IFml A))

/-- Only the main thread is present. -/
noncomputable abbrev initial (V : RA.View A) : St A (Atomic.asig A) (Val A) × Views A :=
  (St.init (program A), Views.init V)

/-- Exact concrete exit, before quotienting private names. -/
def Outcome (m : Mem A) (V : RA.View A) (B : Finset A) (x : Val A)
    (U : RA.View A) (n : Mem A) : Prop :=
  x = .num 1 ∧ ∃ l t, ∃ ht : 0 < t, B = {l} ∧ l ∉ supp m ∧ l ∉ supp V ∧
    U = V.set l (t + 2) ∧ n = m.insert l ⟨history V l t ht 2⟩

end SSA.CASCounterTermination
