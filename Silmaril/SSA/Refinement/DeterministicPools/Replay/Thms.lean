module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Matching

/-!
# Replaying every move from a single autonomous completion

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.DeterministicPools

universe u

open Nom Pool
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {s D : Finset A} {p : Part A W F} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {t : A} {q : E.Q} {T : Tbl A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)}
  {c : Tree (thrSigF A F S).R X} {b : Tree S.R X}

variable (hW : NomSepAlg.W1 A W) (hM : Machine.Acts M.PersAct b) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {L : Set (Tree (thrSigF A F S).R X)}

include hW hM hE hI hsem

/-- Expose the coherent replay behind `schedules`. One autonomous
lower completion suffices. Upper internal steps stutter there and
every observer move can follow, preserving its mark and the relation. -/
theorem completion_replay (hb : Supports (↑s : Set A) b)
    (det : M.OneOut b p.1) (total : NoFault.RunTotal M sem Set.univ Sp s (Tree.thrF b) p)
    (le : NoFault.On M sem {Observations.dead} L Sp s c (Tree.thrF b) p)
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t (Tree.thrF b) p o) (E.part q)) :
    let U := sys M sem E
    ∃ v, U.SReach (D, Cfg.one T t c p o, q) v ∧ v.2.1.pool.dom = ∅ ∧
      ∃ R : (Finset A × Cfg A S W F X × E.Q) → (Finset A × Cfg A S W F X × E.Q) → Prop,
        R (D, Cfg.one T t (Tree.thrF b) p o, q) v ∧
        (∀ u w u', R u w → U.step u u' → R u' w) ∧
        (∀ u w u' i, R u w → U.move u i u' →
          ∃ j w', U.move w j w' ∧ (i = true → j = true) ∧ R u' w') :=
  Proofs.completion_replay hW hM hE hI hsem hb det total le sub st stop fit

end SSA.Refinement.DeterministicPools
