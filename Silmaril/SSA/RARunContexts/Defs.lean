module

public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacyR.Defs
public import Silmaril.SSA.Refinement.ClosedOverPlus.Defs

/-! Release–acquire observations in Neel Krishnaswami's run-typed programs at 990f4482. -/

@[expose] public section

namespace SSA.RARunContexts

open Nom SepAlg Pool RAV
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

variable {A W Mem F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] {S H : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)] {M : Machine A S W}

/-- Run-typed fillings and comparisons in every returning program of
Krishnaswami's grammar. Currency is local to the owned part of memory. -/
structure Compare (R : Over M Mem) (rel : ∀ {α : Type}, Option (Set α) → Option (Set α) → Prop)
    (sem : F → Set (Part A W F)) (ty : HoleTy A W F H) (s : Finset A) (r r' : Fill A S F H) : Prop where
  left : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r
  right : V4b3f8f5b.SC.Pool.Fill.HasRuns M sem ty s r'
  test : ∀ {X : Type} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
    {Q : Finset A → Set (X × Part A W F)} {D : Finset A} {h : W} {V : RA.View A} {m : Mem},
    V4b3f8f5b.SC.Pool.HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp) → R.CurAt V h m →
    rel (closed R (Φ r) V m) (closed R (Φ r') V m)

/-- Inclusion of nonfaulting outcome sets after erasing the histories. -/
abbrev CtxLe (R : Over M Mem) := Compare (F := F) (H := H) R (@OutLe)

/-- Equality as in the author's SC tests. Substitution also excludes reachable faults. -/
abbrev CtxEq (R : Over M Mem) := Compare (F := F) (H := H) R (fun a b => a = b)

end SSA.RARunContexts
