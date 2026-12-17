module

public import Silmaril.SSA.RoundSides.Observer.Defs
import Silmaril.Proofs.SSA.RoundSides.Observer

/-! Observer moves in Neel Krishnaswami's SC pool. -/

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

variable {N : Finset A} {l : MvLbl A W F X} {q' : E.Q} {acc : Bool}

/-- Track an observer move, including transfer of an outbox and its optional run token. -/
theorem move (M : Machine A S W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Invariant sem E D₀ sym m (D, σ, q)) {z : Part A W F} (fit : FitsAt sem σ (E.part q) z)
    (act : E.move q B N l acc q') (mv : Move sem σ (E.part q) l τ (E.part q'))
    (dst : Fits sem τ (E.part q')) (fresh : Disjoint B (D ∪ supp z.1))
    (guard : sym = false → SafeStop m σ.toTbl l) :
    Invariant sem E D₀ sym (m.add false l.made ∅) (D ∪ N ∪ supp z.1, τ, q') :=
  Proofs.move M named fixed h fit act mv dst fresh guard

end SSA.Pool.RoundSides
