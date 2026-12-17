module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms

/-!
# Observations through a prescribed autonomous endpoint

Independent formulation of Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 at
`7b691110cf1b4674d6bfa5a0a45aeaf3c4f6554a`.
See the [authorship notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

/-- At each fitting singleton start, every autonomous completion can reproduce the
start's observations in the original environment, up to renaming fixing the starting
names. Keep the entire endpoint, including its table. No completion is required to exist. -/
def DetThru (M : Machine A S W) (sem : F → Set (Part A W F)) (D : Finset A)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Env A W F X) [MulAction (FinPerm A) E.Q] (D₁ : Finset A) (q : E.Q) (t : A)
    (T : Tbl A W F) (o : Option F), D ⊆ D₁ → Start E D₁ T t p o q →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ (D₂ : Finset A) (σ₂ : Cfg A S W F X),
    (sys M sem E).SReach (D₁, Cfg.one T t c p o, q) (D₂, σ₂, q) → σ₂.pool.dom = ∅ →
    ShLeB387 M sem E D₁ (D₁, Cfg.one T t c p o, q) (D₂, σ₂, q)

end SSA.Pool

namespace SSA.SC.Pool
export _root_.SSA.Pool (DetThru)
end SSA.SC.Pool
