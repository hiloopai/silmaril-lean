module

public import Silmaril.SSA.DeterministicThrough.Defs
public import Silmaril.SSA.KrishnaswamiPoolRunsRo.Thread.EffRConv.Thms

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

/-- One clean solo return that reproduces the start's observations with both the
original observer and its moves disabled. The two comparisons share the very same endpoint. -/
@[expose] def ShowsReturn (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F Y) [MulAction (FinPerm A) E.Q] (G : Finset A) (q : E.Q)
    (T : Tbl A W F) (t : A) (o : Option F) (c : Tree (thrSigF A F S).R Y) (p : Part A W F) : Prop :=
  ∃ K y r, (sys M sem E).SReach (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t y r o, q) ∧
    ShLeB387 M sem E G (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t y r o, q) ∧
    ShLeB387 M sem E.noMv G (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t y r o, q)

end SSA.Pool.DoneBind
