module

public import Silmaril.SSA.Refinement.NoFault.Validity.Thms
public import Silmaril.SSA.Refinement.Outbox.Thms

/-!
# Run postconditions on the no-fault domain

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.11 and `invariant-safety.md` §1.1,
revision `a2ebf544f396e3308a97fe978015623e04822480`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- The principal stop-source obligation of `Outbox.Valid`, including
the bound at every larger knowledge set. -/
def Stops (M : Machine A S W) (sem : F → Set (Part A W F))
    (Sp : Finset A → Set (Part A W F)) (s : Finset A)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ K σ q', (sys M sem E).Reach (D, Cfg.one T t c p o, q) (K, σ, q') →
      Outbox.StopBound Sp t K σ

/-- Every formula admitted as a run token denotes exactly the stop post
at all knowledge sets containing the initial names. `StopOk` gives the
opposite inclusion. This is sufficient, not required, for stop validity. -/
def ExactTokens (sem : F → Set (Part A W F)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) : Prop :=
  ∀ φ, StopOk sem Sp (some φ) → ∀ K, s ⊆ K → sem φ ⊆ Sp K

end SSA.Refinement.NoFault
