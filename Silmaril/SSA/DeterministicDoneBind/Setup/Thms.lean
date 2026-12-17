module

public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRLaws.Thms
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolResumeStep.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Thms
public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Setup

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {H : Env A W F Z} {T : Tbl A W F} {t : A} {o : Option F}
  {p r : Part A W F} {q : E.Q} {x : H.Q} {c : Tree (thrSigF A F S).R Z} {z : Z}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Z] in
/-- Copy autonomous steps to any observer providing the same ambient part. -/
theorem change_observer {J : Env A W F Z} {y : J.Q}
    {v v' : Finset A × Cfg A S W F Z × H.Q}
    (hs : (sys M sem H).SReach v v') (he : H.part v.2.2 = J.part y) :
    (sys M sem J).SReach (v.1, v.2.1, y) (v'.1, v'.2.1, y) :=
  Proofs.change_observer hs he

omit [MulAction (FinPerm A) E.Q] [Nominal A Y] in
/-- Attach a continuation to a clean solo prefix with exactly the same final reservation. -/
theorem follow_done (hW : NomSepAlg.W1 A W) [MulAction (FinPerm A) H.Q]
    (hs : (sys M sem H).SReach (D, Cfg.one T t c p o, x) (K, Cfg.oneRet T t z r o, x))
    (hk : Known H D (Cfg.one T t c p o) x) (hg : H.part x = E.part q) :
    (sys M sem E).SReach (D, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) :=
  Proofs.follow_done hW hs hk hg

end SSA.Pool.DoneBind
