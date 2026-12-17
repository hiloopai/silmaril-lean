module

public import Silmaril.SSA.RunCong.Holed.Thms
public import Silmaril.SSA.RunCong.Closed.Thms

/-!
# SC contextual refinement in programs typed on runs

Independent extension of Neel Krishnaswami's *ssa-v2*, refinement §4.15,
rows 6–7. See `docs/ssa/ssa-v2/comparisons/run-contexts.md`.
-/

@[expose] public section

namespace SSA.RunContexts

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S H : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [∀ k, Nominal A (H.Arg k)] [∀ k, Nominal A (H.Ret k)]

/-- Both fillings have the declared hole types on runs. Every closing
program preserves possible exits, divergence and blocking from left to
right, with neither scheduler faulting. Any compatible idle frame is allowed. -/
structure CtxLe (M : Machine A S W) (sem : F → Set (Part A W F)) (ty : HoleTy A W F H)
    (s : Finset A) (r r' : Fill A S F H) : Prop where
  left : Fill.HasRuns M sem ty s r
  right : Fill.HasRuns M sem ty s r'
  test : ∀ {X : Type u} [Nominal A X] {Φ : Fill A S F H → Tree (thrSigF A F S).R X}
    {Q : Finset A → Set (X × Part A W F)} {D : Finset A} {h f w : W},
    HoledRuns M sem ty Φ Q (fun _ => ∅) D (h, emp) → s ⊆ D → Join h f w →
      OutLe (M.withSched.outPlus (run (St.init (Φ r).forget)) w)
        (M.withSched.outPlus (run (St.init (Φ r').forget)) w)

/-- Mutual contextual refinement. Equality of two fault answers does not suffice. -/
def CtxEq (M : Machine A S W) (sem : F → Set (Part A W F)) (ty : HoleTy A W F H)
    (s : Finset A) (r r' : Fill A S F H) : Prop :=
  CtxLe M sem ty s r r' ∧ CtxLe M sem ty s r' r

end SSA.RunContexts
