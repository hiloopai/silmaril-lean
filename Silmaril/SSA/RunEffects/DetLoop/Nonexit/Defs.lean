module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-!
# Finite SC observations bounded by nonreturning base programs

Silmaril, 17 December 2026. Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.10, asks for determinacy
through feedback. The finite bounds can depend on the round number.
-/

@[expose] public section

namespace SSA.RunEffects.DetLoop

universe u
open Nom SepAlg Pool
open scoped ProdAlg Pointwise

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

/-- Every finite observation is possible for some supported approximant. Each
approximant is below a base lift valid with empty exit and stop posts, possibly
at its own larger reservation. No uniform witness or infinite test is assumed. -/
def NonexitBounds (M : Machine A S W) (sem : F → Set (Part A W F))
    (D : Finset A) (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (K : Finset A) (q : E.Q)
    (t : A) (T : Tbl A W F) (o : Option F), D ⊆ K → Start E K T t p o q →
    Fits sem (Cfg.one T t c p o) (E.part q) → ∀ J σ q',
    (sys M sem E).Reach (K, Cfg.one T t c p o, q) (J, σ, q') →
    ∃ (a : Tree (thrSigF A F S).R X) (s : Finset A) (b : Tree S.R X) (J' : Finset A) (τ : Cfg A S W F X),
      Supports (↑D : Set A) a ∧
      (sys M sem E).Reach (K, Cfg.one T t a p o, q) (J', τ, q') ∧
      (σ.pool.dom = ∅ → τ.pool.dom = ∅) ∧
      LeRet M sem (D ∪ s) a b.thrF p ∧
      ValidRuns M sem (fun _ => ∅) (fun _ => ∅) (D ∪ s) b.thrF p

/-- It is possible to reach bottom with the machine resource empty. Preserve thread tokens,
the table, reservation and observer state at every fitting named start. -/
def Releases (M : Machine A S W) (sem : F → Set (Part A W F))
    (D : Finset A) (b : Tree S.R X) (p : Part A W F) : Prop :=
  ∀ (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] (K : Finset A) (q : E.Q)
    (t : A) (T : Tbl A W F) (o : Option F), D ⊆ K → Start E K T t p o q →
    Fits sem (Cfg.one T t b.thrF p o) (E.part q) →
    (sys M sem E).Reach (K, Cfg.one T t b.thrF p o, q) (K, Cfg.one T t ⊥ (emp, p.2) o, q)

end SSA.RunEffects.DetLoop
