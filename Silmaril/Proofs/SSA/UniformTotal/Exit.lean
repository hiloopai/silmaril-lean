module

public import Silmaril.SSA.UniformTotal.Meet.Thms
public import Silmaril.SSA.KrishnaswamiPoolRunsTot.Thread.PoolTotDiv.Return.Thms

/-! Independent Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2*,
`notes/concurrent/total-runs.md` §§3.4–4 at
`d074be4b2ee66ad5192b7889c8ffc0100a9e300d`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.TotalBounds.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m m' : WithTop ℕ} {O : Finset ℕ}

variable {b : Tree (thrSigF A F S).R X} {Q : Finset ℕ → Set (X × Part A W F)} {x : X}

/-- Project an SC total post independent of the reservation to a valid post on runs. -/
theorem project (tot : M.SafeDTotRev True sem lvl (fun L _ => Q L) (fun _ _ => ∅) D b p m O) :
    ValidRuns M sem (fun _ => {v | ∃ L, v ∈ Q L}) (fun _ => ∅) D b p := by
  exact (tot.safeD.conseq (fun _ => subset_rfl) (fun _ _ ⟨_, h⟩ => h)).validRuns
    (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)

/-- A common lower tree connects the return to a total post at some lockset. -/
theorem return_mem (hw : NomSepAlg.W1 A W) (start : HasStart S X sem D p)
    (ro : LeRet M sem D c (Tree.ret x) p) (le : LeRet M sem D c b p)
    (tot : M.SafeDTotRev True sem lvl (fun L _ => Q L) (fun _ _ => ∅) D b p m O) :
    ∃ L, (x, p) ∈ Q L := by
  have v := LeR.validRuns hw (fun _ _ _ _ _ _ h => h) le (project tot)
  obtain ⟨_, _, h⟩ := LeRet.mem_post start ro v
  exact h

/-- Read-only refinement of a total witness excludes the bottom alternative
at a fitting start, even without threadwise safety of the lower tree. -/
theorem ro_return {Q' : PostT A W F X} {Sp : PostP A W F}
    (start : HasStart S X sem D p) (ro : RoR M sem D c p) (le : LeRet M sem D c b p)
    (tot : M.SafeDTotRev True sem lvl Q' Sp D b p m O) :
    ∃ x, LeRet M sem D c (Tree.ret x) p := by
  refine ro.resolve_right fun bot => ?_
  obtain ⟨E, _, K, q, t, T, o, sub, st, fit⟩ := start
  have div := bot.div_of_le_bot sub st (fits_one_iff.mp fit)
  exact tot.not_divAt sub T t o q q (le.shows.divAt E K q t T o sub st (stopOk_empty _)
    (fits_one_iff.mp fit) q ⟨_, _, .refl _, div⟩)

end SSA.Pool.TotalBounds.Proofs
