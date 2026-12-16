module

public import Silmaril.SSA.Refinement.RunValidity.Defs

/-!
# What a principal can leave at stop

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§§1.1, 4, 6, revision `5f29657e4c03b9bd407e591ba9a912bad3c82c35`.
Independent Silmaril definitions for (R-s) after (O2). See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.Refinement.StopTransfer

universe u

open Nom Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

/-- Exact parts left by actual principal stop steps, over the eligible
singleton starts of the order. A deposit can be attached or detached.
The observer, principal id and knowledge at stop are existential. -/
def deposits (M : Machine A S W) (sem : F → Set (Part A W F))
    (Sp : Finset A → Set (Part A W F)) (s : Finset A)
    (c : Tree (thrSigF A F S).R X) (p : Part A W F) : Set (Part A W F) :=
  {r | ∃ (E : Pool.Env A W F X) (act : MulAction (FinPerm A) E.Q), ∃ D q t T o,
    letI := act
    s ⊆ D ∧ Start E D T t p o q ∧ StopOk sem Sp o ∧ Fits sem (Cfg.one T t c p o) (E.part q) ∧
      ∃ x y, (sys M sem E).Reach (D, Cfg.one T t c p o, q) x ∧ RunValidity.StopStep M sem E t r x y}

/-- If a part passes at every index above some finite set, it already
passes wherever the initial names and the part's support are known. -/
def Reflects (s : Finset A) (Sp : Finset A → Set (Part A W F)) : Prop :=
  ∀ r K L, s ∪ supp r ⊆ K → (∀ Z, L ⊆ Z → r ∈ Sp Z) → r ∈ Sp K

end SSA.Refinement.StopTransfer
