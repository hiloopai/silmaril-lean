module

public import Silmaril.SSA.CASWinners.Competition.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Flip.Thms

/-! Local ownership hypotheses of Neel Krishnaswami’s *ssa-v2*,
`notes/concurrent/ra/cas.md` §7.1. -/

@[expose] public section
namespace SSA.CASWinners

open Nom RAV RAV.Atomic SepAlg
open scoped ProdAlg
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

/-- The same-view hypothesis of Krishnaswami's `LockFam.unlock_excl`. -/
def Exclusive (J : VAssn A Fam Fml) : Prop :=
  ∀ (V : RA.View A) (a b p : APart A Fam Fml), a ∈ J V → b ∈ J V → ¬ Join a b p

/-- The local decomposition at the point of unlock in RA-K. The caller
has the token and J, the atomic extension satisfies G6, and G is any rest. -/
def Owns (sem : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (Q : Fam) (J : VAssn A Fam Fml) (q : ℚ) (l : A) (V : RA.View A) (m : Mem A) : Prop :=
  ∃ p x G Gx z : APart A Fam Fml, p ∈ vstar (atTok Fml q l Q) J V ∧
    AtInv sem app x z.1 ∧ Join x G Gx ∧ Join p Gx z ∧ z.1.1 = m

/-- A suffix of the physical history while ownership is retained.
At each append a holding of J must coexist with that entry's deposit.
The owner and its part can change. There is no condition on other addresses. -/
inductive Kept (sem : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (Q : Fam) (J : VAssn A Fam Fml) (start : Hist A) : Hist A → Prop where
  | refl : Kept sem app Q J start start
  | append {h : Hist A} {v : Val A} {P V : RA.View A} {r s p : APart A Fam Fml}
    (prev : Kept sem app Q J start h) (holder : r ∈ J V)
    (deposit : s ∈ sem (app Q v) P) (compatible : Join r s p) :
    Kept sem app Q J start (h.add (h.lastTs + 1) (Nat.succ_pos _) (v, P))

end SSA.CASWinners
