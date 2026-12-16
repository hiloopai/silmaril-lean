module

public import Silmaril.SSA.Refinement.NoFault.Validity.Thms

/-!
# Nonblocking runs and the two rigid bounds

Independent results on **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.5(ii), 4.11, revision
`a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- None of these observations is attainable at any named start.
For the singleton joint dead test, this is the proposed nonblocking predicate. -/
def Avoids (M : Machine A S W) (sem : F → Set (Part A W F))
    (tests : Set (Test A S W F X)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ P ∈ tests, ∀ q', ¬ At M sem P E D (Cfg.one T t c p o) q q'

end SSA.Refinement.NoFault
