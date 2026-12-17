module

public import Silmaril.SSA.DeterministicThrough.Defs
import Silmaril.Proofs.SSA.DeterministicThrough.Clean

/-! Comparing the two §7.14 formulations of Neel Krishnaswami. -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

/-- Every autonomous empty endpoint under the revised predicate is a single return
with the original table, id and token. No machine law is required. -/
theorem DetThruDone.clean (h : DetThruDone M sem D c p)
    (sub : D ⊆ K) (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q))
    (run : (sys M sem E).SReach (K, Cfg.one T t c p o, q) (L, σ, q)) (empty : σ.pool.dom = ∅) :
    ∃ z r, σ = Cfg.oneRet T t z r o :=
  DeterministicThroughProofs.DetThruDone.clean h sub st fit run empty

/-- The revised predicate implies the historical one even for endpoints whose
table and outbox were left unspecified. -/
theorem DetThruDone.thru (h : DetThruDone M sem D c p) : DetThru M sem D c p :=
  DeterministicThroughProofs.DetThruDone.thru h

end SSA.Pool

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (clean thru)
end SSA.SC.Pool.DetThruDone
