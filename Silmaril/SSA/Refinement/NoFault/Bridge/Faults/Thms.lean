module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Defs

/-!
# Fault freedom on reachable states

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §§4.11–4.12
and `notes/concurrent/invariant-safety.md` §§1.6, 3.2, revision
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. See `NOTICES/KrishnaswamiSSA`.
Independent results using Krishnaswami's public SC pool definitions.
-/

public section

namespace SSA.Refinement.NoFault

universe u

open Nom Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {E : Pool.Env A W F X} {u v : Finset A × Cfg A S W F X × E.Q}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Use the official predicate throughout the invariant in `NoFault.split_sim`. -/
theorem free_iff_no_lFault :
    Free M sem E u ↔ ∀ v, (sys M sem E).Reach u v → ¬ LFault M sem v.1 v.2.1 := by
  simp only [Free, LocalOutcomes.lfault_iff]

variable {Q : A → Finset A → Set (X × Part A W F)}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem FreeQ.reach (h : FreeQ M sem Q E u) (hr : (sys M sem E).Reach u v) :
    FreeQ M sem Q E v :=
  fun _ tail => h _ (hr.trans tail)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem FreeQ.free (h : FreeQ M sem Q E u) : Free M sem E u :=
  free_iff_no_lFault.mpr (fun v run => (h v run).1)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Allowing all results at every id recovers precisely the fault-only invariant. -/
theorem freeQ_univ : FreeQ M sem (fun _ _ => Set.univ) E u ↔ Free M sem E u :=
  ⟨FreeQ.free, fun h v run => ⟨free_iff_no_lFault.mp h v run, fun _ _ _ _ => Set.mem_univ _⟩⟩

end SSA.Refinement.NoFault
