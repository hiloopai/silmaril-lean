module

public import Silmaril.SSA.RunContexts.Defs
public import Silmaril.SSA.Refinement.ClosedOverPlus.Defs

/-! Tests of Neel Krishnaswami's non-atomic RA machine in SC programs typed on runs. -/

@[expose] public section

namespace SSA.RAStandardOrder

open Nom SepAlg Pool RAV
open Refinement.ClosedOverPlus (closed)
open scoped ProdAlg

variable {A W Mem F : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] {S H : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)] {M : Machine A S W}

/-- Each closing test starts a main with empty tokens. Its view is current on
the owned part only. Compare fault-free outcomes after erasing exit histories. -/
structure CtxLe (R : Over M Mem) (sem : F → Set (Part A W F)) (ty : HoleTy A W F H)
    (s : Finset A) (r r' : Fill A S F H) : Prop where
  left : Fill.HasRuns M sem ty s r
  right : Fill.HasRuns M sem ty s r'
  test : ∀ {X : Type} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
    {Q : Finset A → Set (X × Part A W F)} {D : Finset A} {h : W} {V : RA.View A} {m : Mem},
    HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp) → s ⊆ D → R.CurAt V h m →
    OutLe (closed R (Φ r) V m) (closed R (Φ r') V m)

/-- Mutual refinement. A reachable fault on either side violates the test. -/
def CtxEq (R : Over M Mem) (sem : F → Set (Part A W F)) (ty : HoleTy A W F H)
    (s : Finset A) (r r' : Fill A S F H) : Prop :=
  CtxLe R sem ty s r r' ∧ CtxLe R sem ty s r' r

end SSA.RAStandardOrder
