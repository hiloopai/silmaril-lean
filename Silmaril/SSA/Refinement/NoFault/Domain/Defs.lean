module

public import Silmaril.SSA.Refinement.Observations.Thms

/-!
# The domain and observations of an open-pool order

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §§4.5, 4.11,
revision `a2ebf544f396e3308a97fe978015623e04822480`.
See `NOTICES/KrishnaswamiSSA`. This independent parameterization leaves
the original four observations and the named-start quantifiers unchanged.
-/

@[expose] public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

/-- Restrict the comparison to a domain at the given part, names and stop post.
Domain membership is required of both trees. -/
structure On (M : Machine A S W) (sem : F → Set (Part A W F)) (tests : Set (Test A S W F X))
    (L : Set (Tree (thrSigF A F S).R X)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c d : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop where
  left : c ∈ L
  right : d ∈ L
  pool : ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o,
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    PoolOrder M sem tests E D (Cfg.one T t c p o) (Cfg.one T t d p o) q

/-- The absence of autonomous divergence and joint stuck states (§4.5(iii)),
beside a chosen class of environments. Marked infinite interaction is allowed. -/
def RunTotal (M : Machine A S W) (sem : F → Set (Part A W F))
    (envs : Set (Pool.Env A W F X)) (Sp : Finset A → Set (Part A W F))
    (s : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] D q t T o, E ∈ envs →
    s ⊆ D → Start E D T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ q', ¬ DivAt M sem E D (Cfg.one T t c p o) q q' ∧
      ¬ At M sem dead E D (Cfg.one T t c p o) q q'

end SSA.Refinement.NoFault
