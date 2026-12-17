module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-! Progress tests for Neel Krishnaswami's total-runs.md §3.1 (T0). -/

@[expose] public section

namespace SSA.TotalRunRules

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X]

variable (M : Machine A S W) (sem : F → Set (Part A W F))

/-- Exclude an autonomous divergence following any finite prefix, at every
named fitting start allowed by the stop post. This is the progress conjunct of T0. -/
def NoDivAt (Sp : Finset A → Set (Part A W F)) (D : Finset A)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] K q t T o,
    D ⊆ K → Start E K T t p o q → StopOk sem Sp o → Fits sem (Cfg.one T t c p o) (E.part q) →
    ∀ q', ¬ DivAt M sem E K (Cfg.one T t c p o) q q'

/-- Test initial autonomous divergence only, with a stationary observer. -/
def Quiet (D : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ K g t T o, D ⊆ K → Start (Env.quiet A W F X) K T t p o g →
    Fits sem (Cfg.one T t c p o) g →
    ¬ (sys M sem (Env.quiet A W F X)).Div (K, Cfg.one T t c p o, g)

end SSA.TotalRunRules
