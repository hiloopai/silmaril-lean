module

public import Silmaril.SSA.RunEffects.Bounds.Thms
public import Silmaril.SSA.Refinement.DeterministicPools.RunEffects.Thms

/-! Determinacy below a total program of Neel Krishnaswami's *ssa-v2*,
decision 71. The deterministic bound itself need not be assumed total. -/

public section

namespace SSA.RunEffects

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
include hw he hi hp h0 hs

theorem Proofs.rigid (det : Det M sem Sp D d p) (total : NoFault.RunTotal M sem Set.univ Sp D d p)
    (le : LeR M sem Sp D c d p) : EquivR M sem Sp D c d p := by
  obtain ⟨b, hb, hdet, bound⟩ := det
  have pers : Machine.Acts M.PersAct b :=
    ⟨fun _ => True, trivial, fun _ a _ _ _ => ⟨hp a, fun _ => trivial⟩⟩
  have one := hdet _ rfl _ _ (SepAlg.join_emp p.1)
  have done : NoFault.RunTotal M sem Set.univ Sp D b.thrF p := by
    by_cases hx : ∃ B x w, M.Exits b p.1 B x w
    · obtain ⟨_, _, _, exit⟩ := hx
      exact DeterministicPools.total_of_progress hw pers h0 hb one.1 (one.of_exit exit).1
    · intro E _ K q t T o _ sub start ok fit
      exact (hx (DeterministicPools.exit_of_lower_total hw pers hi hs hb one.1 total bound.shows
        sub start ok (fits_one_iff.mp fit))).elim
  exact ⟨le, bound.trans (DeterministicPools.rigid_runs hw pers he hi hs hdet done (le.trans bound))⟩

end SSA.RunEffects
