module

public import Silmaril.SSA.Refinement.UniformSwap.RankSquare.Defs

/-!
# Testing with an explicit stop post

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap

open Sys.MarkRank Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml]
  {A A' Y Z : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 A] [Nominal 𝔸 A'] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Only test starts with a token admitting the stop post. A forked
child can stop with the resources promised by its token. -/
def Demand (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (k : Test.{u}) (D : Finset 𝔸)
    (a b : Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml) : Prop :=
  ∀ (E : Env 𝔸 W Fml Z) [MulAction (FinPerm 𝔸) E.Q] T t o q, Start E D T t p o q →
    StopOk sem Sp o → Fits sem (Cfg.one T t a p o) (E.part q) →
    Pass (sys M sem E) k (D, Cfg.one T t a p o, q) → Pass (sys M sem E) k (D, Cfg.one T t b p o, q)

/-- Compare every mark test beside any fitting, named observer. Larger
known sets allow other threads to know names private to the comparison. -/
def Demands (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)) (D : Finset 𝔸)
    (a b : Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml) : Prop :=
  ∀ U, D ⊆ U → ∀ k, Demand M sem Sp k U a b p

/-- Both trees meet the same tests and are safe at their type. -/
structure MarkEq (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (Q : Finset 𝔸 → Set (Z × Part 𝔸 W Fml)) (Sp : Finset 𝔸 → Set (Part 𝔸 W Fml))
    (D : Finset 𝔸) (a b : Tree (thrSigF 𝔸 Fml S).R Z) (p : Part 𝔸 W Fml) : Prop where
  safe : M.SafeDRev sem Q Sp D a p
  safe' : M.SafeDRev sem Q Sp D b p
  forward : Demands M sem Sp D a b p
  backward : Demands M sem Sp D b a p

end SSA.Pool.UniformSwap
