module

public import Silmaril.SSA.RoundSides.State.Defs
import Silmaril.Proofs.SSA.RoundSides.State

/-! Fresh allocation in Neel Krishnaswami's SC pool. -/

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

/-- At a known cut the exclusions start empty, even with old results in the outbox. -/
theorem init (known : Known E D σ q) {ids : Finset A} (sub : ids ⊆ D) :
    Invariant sem E D sym (Sides.start ids) (D, σ, q) :=
  Proofs.init known sub

omit [Infinite A] in
/-- No selected id or allocation is forgotten. -/
theorem extend (m : Sides A) (i : Bool) (B C : Finset A) : Extends m (m.add i B C) :=
  Proofs.extend m i B C

omit [Infinite A] in
/-- Reserve the new entries and children with the names learned by the transition. -/
theorem reserve (h : Reserved D₀ m D) {D' : Finset A} (hd : D ⊆ D') (hb : B ⊆ D') (hc : C ⊆ D') :
    Reserved D₀ (m.add i B C) D' :=
  Proofs.reserve h hd hb hc

/-- Fresh allocations can be recorded before executing the actor. -/
theorem refresh (named : NamedKeys sem) (h : Invariant sem E D₀ sym m (D, σ, q))
    (hb : Disjoint B D) (hc : Disjoint C D) :
    Separated sem D₀ (m.add i B C) sym σ (E.part q) :=
  Proofs.refresh named h hb hc

end SSA.Pool.RoundSides
