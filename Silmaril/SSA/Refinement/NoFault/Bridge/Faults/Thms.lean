module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Defs
import Silmaril.Proofs.SSA.Refinement.NoFault.Bridge.Faults

/-!
# Local faults, stuck observations and the result invariant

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

variable {s D : Finset A} {c d : Tree (thrSigF A F S).R X} {p : Part A W F} {o : Option F}
  {Sp : Finset A → Set (Part A W F)} {σ τ : Cfg A S W F X} {E : Pool.Env A W F X}
  {q q' : E.Q} {u v : Finset A × Cfg A S W F X × E.Q}

open Pool.LocalOutcomes

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The two local checks agree at every tree, part, token and known set. -/
theorem threadFault_iff_thrFault :
    ThreadFault M sem D o c p ↔ ThrFault M sem D c p o :=
  BridgeProofs.threadFault_iff

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- No fit, support, persistence or machine law is required. -/
theorem localFault_iff_lFault : LocalFault M sem D σ ↔ LFault M sem D σ :=
  BridgeProofs.localFault_iff

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- Use the official predicate throughout the invariant in `NoFault.split_sim`. -/
theorem free_iff_no_lFault :
    Free M sem E u ↔ ∀ v, (sys M sem E).Reach u v → ¬ LFault M sem v.1 v.2.1 :=
  BridgeProofs.free_iff

omit [∀ k, Nominal A (S.Arg k)] in
/-- Exact characterization of the five observations on any domain. -/
theorem on_dead_iff {L : Set (Tree (thrSigF A F S).R X)} :
    On M sem {dead} L Sp s c d p ↔
      c ∈ L ∧ d ∈ L ∧ ShowsLeS M sem Sp s c d p ∧ ShowsStuckS M sem Sp s c d p :=
  BridgeProofs.on_dead_iff

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The independent dead test already uses Krishnaswami's exact observation. -/
theorem at_dead_iff_stuckAt :
    At M sem dead E D σ q q' ↔ StuckAt M sem E D σ q q' := Iff.rfl

/-- Interpret the §4.11 proposal with the public G2 clause. -/
theorem leS_iff :
    NoFault.LeS M sem Sp s c d p ↔ Domain M sem Sp s c p ∧ Domain M sem Sp s d p ∧
      ShowsLeS M sem Sp s c d p ∧ ShowsStuckS M sem Sp s c d p :=
  on_dead_iff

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
