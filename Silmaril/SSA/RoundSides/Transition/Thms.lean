module

public import Silmaril.SSA.RoundSides.State.Thms
import Silmaril.Proofs.SSA.RoundSides.Transition

/-! Thread transitions in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {N : Finset A} {t : A} {c : Tree (thrSigF A F S).R X} {p : Part A W F}

/-- Track a native step. Symmetric mode excludes a selected return. -/
theorem step (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Invariant sem E D₀ sym m (D, σ, q)) {z : Part A W F} (fit : FitsAt sem σ (E.part q) z)
    (st : Step M sem σ (E.part q) t B N τ) (fresh : Disjoint B (D ∪ supp z.1))
    (guard : sym = true → t ∈ m.ids → t ∉ τ.out.dom) :
    Invariant sem E D₀ sym (m.after t B τ) (D ∪ N ∪ supp z.1, τ, q) :=
  Proofs.step hW named fixed h fit st fresh guard

end SSA.Pool.RoundSides
