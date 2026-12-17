module

public import Silmaril.SSA.RunEffects.Reservation.Defs
public import Silmaril.SSA.RunEffects.Determinacy.Thms
public import Silmaril.SSA.RunEffects.Sequence.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLeRFrame.Thms

/-! Independent pool proofs for Neel Krishnaswami’s §7.1–2. -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

namespace Proofs

omit [∀ k, Nominal A (S.Arg k)] in
theorem nb_iff : NbR M sem Sp D c p ↔ Nb M sem Sp D c p := by
  constructor
  · rintro h E _ K q t T o sub st ok fit _ rfl q' dead
    exact NoFault.avoids_bot (M := M) (tests := {Observations.dead}) E K q t T o sub st ok
      (fits_one_iff.mp fit) Observations.dead rfl q' (h E K q t T o sub st ok fit q' dead)
  · intro h E _ K q t T o sub st ok fit q' dead
    exact (h E K q t T o sub st ok fit Observations.dead rfl q' dead).elim

variable (hw : NomSepAlg.W1 A W) (he : M.Equivariant) (hi : M.NoInvent)
  (hp : ∀ a, M.PersAct a) (h0 : ∀ a w, M.step a w ≠ some ∅)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
include hw he hi hp h0 hs

theorem rigid (det : DetR M sem D d p) (total : NoFault.RunTotal M sem Set.univ (fun _ => ∅) D d p)
    (le : LeRet M sem D c d p) : EquivRet M sem D c d p := by
  obtain ⟨s, b⟩ := det
  have tot : NoFault.RunTotal M sem Set.univ (fun _ => ∅) (D ∪ s) d p :=
    fun E _ K q t T o mem sub => total E K q t T o mem (Finset.subset_union_left.trans sub)
  have back := (Det.rigid hw he hi hp h0 hs b tot (le.mono Finset.subset_union_left)).2
  exact ⟨le, (RunOrder.forget_ret_iff hw hs he le.valid'.sup le.valid.sup).mp back⟩

end Proofs
end SSA.RunEffects.Reserved
