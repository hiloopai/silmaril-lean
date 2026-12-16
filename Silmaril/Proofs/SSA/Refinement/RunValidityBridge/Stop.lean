module

public import Silmaril.SSA.Refinement.RunValidityBridge.Source
public import Silmaril.SSA.ThreadLaws.ForkJoin.Thms

/-! Silmaril proofs for Neel Krishnaswami's *ssa-v2*, decision 67.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Refinement.RunValidity.Bridge

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

variable {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Pool.Env A W F X}
  {Sp : Finset A → Set (Part A W F)} {s D : Finset A} {q q' : E.Q} {t i : A}
  {T : Tbl A W F} {o a : Option F} {p r : Part A W F} {x : X}
  {c c' : Tree (thrSigF A F S).R X} {Post : Finset A → Set (X × Part A W F)}
namespace Proofs
variable {κ : (thrSigF A F S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF A F S).R X}

theorem stop_iff [MulAction (FinPerm A) E.Q]
    (he : Start E D T t p o q) (ho : StopOk sem Sp o)
    (hf : Fits sem (Cfg.one T t (stopN κ) p o) (E.part q)) :
    Pool.ValidRuns M sem Post Sp D (stopN κ) p ↔
      Supports (↑D : Set A) (stopN κ) ∧ ∀ K, D ⊆ K → p ∈ Sp K := by
  constructor
  · intro hv
    refine ⟨hv.sup, fun K hd => ?_⟩
    exact (hv.runs E K q t T o hd (he.mono hd) ho hf _ _ _ (.refl _)).stop κ p
      (FMap.val_single_self ..)
  · rintro ⟨hs, hall⟩
    let R := fun K : Finset A => {r : Part A W F | r = p ∧ D ⊆ K}
    have h : M.SafeDRev sem (fun _ => ∅) R D (stopN κ) p :=
      Machine.safeD_stopRev hs ⟨rfl, Finset.Subset.refl _⟩
    have hv := Machine.SafeDRev.validRuns (Sp := R) (Q := fun _ => ∅) (fun _ _ _ => Set.Subset.rfl)
      (fun _ _ hk _ hr => ⟨hr.1, hr.2.trans hk⟩) h
    exact hv.conseq (fun _ => Set.empty_subset _) (fun K _ ⟨eq, hd⟩ => eq.symm ▸ hall K hd)

end Proofs
end SSA.Refinement.RunValidity.Bridge
