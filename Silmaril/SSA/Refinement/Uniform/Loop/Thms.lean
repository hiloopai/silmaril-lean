module

public import Silmaril.SSA.Refinement.Uniform.Loop.Defs
public import Silmaril.SSA.Refinement.NoFault.Defs
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms
import Silmaril.Proofs.SSA.Refinement.Uniform.Comparison

/-!
# Unrestricted uniformity fails even under progress

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

variable {D : Finset ℤ} {x : ℤ} {p : Share}

theorem initialEntry : ((0 : ℤ), initial) ∈ Machine.namesPost (entries ℤ) {0} :=
  Proofs.initialEntry

/-- No finite set of parameters can compensate for all erased keys. -/
theorem notKeepsNames (sd : Finset ℤ) : ¬ KeepsNames sd (entries ℤ) erase :=
  Proofs.notKeepsNames sd

/-- All ordinary uniformity hypotheses, including safety for both invariants. -/
theorem hypotheses :
    UnifHypRev machine sem (Machine.namesPost (entries ℤ)) (Machine.namesPost (entries Unit))
      ∅ linked ranked erase :=
  Proofs.hypotheses

/-- The square commutes for the four released tests and for the proposed no-fault order. -/
theorem square (hx : x ∈ D)
    (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    Pool.EquivRev machine sem D (projected x) (ranked ()) p ∧
      NoFault.EquivS machine sem (fun _ => ∅) D (projected x) (ranked ()) p :=
  Proofs.square hx hm

/-- The same premise in Krishnaswami’s R0 order, including run validity. -/
theorem squareRuns (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    EquivRet machine sem D (projected x) (ranked ()) p :=
  Proofs.squareRuns hx hm

/-- The mapped loop refines the original loop at every supported entry. -/
theorem reverseRuns (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    LeRet machine sem D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  Proofs.reverseRuns hx hm

/-- The two loops agree on complete pools and observer reachability. -/
theorem finiteAgreement (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    ShowsFinS machine sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked ()) p ∧
      ShowsFinS machine sem (fun _ => ∅) D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  Proofs.finiteAgreement hx hm

/-- Deadlock also transfers forward. The reverse direction is part of `reverseRuns`. -/
theorem deadForward (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    ShowsStuckS machine sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked ()) p :=
  Proofs.deadForward hx hm

/-- Both loops can diverge autonomously at exactly the same observer endpoints. -/
theorem divAtAgreement {E : Pool.Env ℤ World Formula Unit} [MulAction (FinPerm ℤ) E.Q]
    {T t o q q'} (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger linked x) p o) (E.part q)) :
    DivAt machine sem E D (Cfg.one T t (Tree.dagger linked x) p o) q q' ↔
      DivAt machine sem E D (Cfg.one T t (Tree.dagger ranked ()) p o) q q' :=
  Proofs.divAtAgreement hx hm hs hf

/-- Forward comparison fails even for the four released observations. -/
theorem notShows :
    ¬ ShowsLeS machine sem (fun _ => ∅) {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  Proofs.notShows

theorem notLe : ¬ Pool.LeRev machine sem {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  fun h => notShows h.shows

theorem notLeRet : ¬ LeRet machine sem {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  fun h => notShows h.shows

theorem notLeS : ¬ NoFault.LeS machine sem (fun _ => ∅) {0}
    (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  fun h => notShows (showsLeS_iff.mpr fun E _ D q t T o sub st ok fit =>
    (h.3 E D q t T o sub st ok fit).1)

end SSA.Refinement.Uniform
