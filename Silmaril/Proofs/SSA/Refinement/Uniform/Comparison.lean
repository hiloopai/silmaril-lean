module

public import Silmaril.Proofs.SSA.Refinement.Uniform.Divergence
public import Silmaril.Proofs.SSA.Refinement.Uniform.Square
public import Silmaril.Proofs.SSA.Refinement.Uniform.Descent
public import Silmaril.Proofs.SSA.Refinement.Uniform.Chain
public import Silmaril.SSA.Refinement.Context.Uniform.Thms
public import Silmaril.SSA.Refinement.RunOrder.Pool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Thread.PoolUnifEq.Thms

/-!
# Isolating the marked-infinite observation

Extends Silmaril’s `LocalPoolUniformity` comparison to R0 and joint deadlock.

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.Uniform

open Nom Pool SepAlg
open PoolTraces.Uniformity (Rank Ledger Credit permits extendsMap)
open scoped Pointwise ProdAlg PoolTraces.Uniformity

namespace Proofs

variable {D : Finset ℤ} {x : ℤ} {p : Share}

theorem keyKnown (h : Supports (↑D : Set ℤ) (Tree.ret x : Code ℤ)) : x ∈ D :=
  (Ref.supp_of_supports_ret h) (by simp [supp_name])

theorem supportsKey (h : x ∈ D) : Supports (↑D : Set ℤ) (Tree.ret x : Code ℤ) :=
  fun π hπ => (Tree.smul_ret π _).trans (congrArg Tree.ret (hπ _ h))

theorem hypotheses :
    UnifHypRev machine sem (Machine.namesPost (entries ℤ)) (Machine.namesPost (entries Unit))
      ∅ linked ranked erase where
  hW := w1
  hM := Designated.Ref.Model.mt_persAct localAct w1
  hE := Designated.Ref.Model.mt_equivariant equivariant
  hI := Designated.Ref.Model.mt_noInvent noInvent w1
  hsem := equivSem
  hJ := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩
  hJ' := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩
  hcs := linkedSupp
  hcs' := rankedSupp
  hτs := fun _ _ _ => rfl
  hc := fun _ _ _ _ hx hm => safeLinked (keyKnown hx) hm
  hc' := fun _ _ _ _ _ hm => safeRanked hm
  hτJ := fun _ _ _ h => h

theorem initialEntry : ((0 : ℤ), initial) ∈ Machine.namesPost (entries ℤ) {0} :=
  ⟨⟨0, rfl⟩, by simp [suppInitial]⟩

theorem notKeepsNames (sd : Finset ℤ) : ¬ KeepsNames sd (entries ℤ) erase := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset sd
  intro h
  have hx := h l initial ⟨0, rfl⟩
  have hu : supp (𝔸 := ℤ) (erase l) = ∅ :=
    Finset.subset_empty.1 (supp_subset fun _ _ => rfl)
  rw [supp_name, hu, suppInitial, Finset.union_empty, Finset.union_empty] at hx
  exact hl (hx (Finset.mem_singleton_self _))

theorem notShows :
    ¬ ShowsLeS machine sem (fun _ => ∅) {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  fun h => rankedNoInfs (h.infs observer _ _ _ _ _ subset_rfl startObserver
    (fun _ => rfl) ⟨_, startFit _⟩ linkedInfs)

theorem squareRuns (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    EquivRet machine sem D (projected x) (ranked ()) p := by
  obtain ⟨h, h'⟩ := square hx hm
  have a := h.1.safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  have b := h.1.safe'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
  exact ⟨(RunOrder.leR_iff a b).mpr h'.1, (RunOrder.leR_iff b a).mpr h'.2⟩

theorem finiteAgreement (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    ShowsFinS machine sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked ()) p ∧
      ShowsFinS machine sem (fun _ => ∅) D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  showsFin_unif_equivRev hypotheses (fun _ _ _ _ ha hp => (square (keyKnown ha) hp).1)
    (Finset.empty_subset _) (supportsKey hx) hm

theorem reverseRuns (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    LeRet machine sem D (Tree.dagger ranked ()) (Tree.dagger linked x) p := by
  have rev := LeRev.unif' hypotheses (fun _ _ _ _ ha hp => (square (keyKnown ha) hp).1.2)
    (Finset.empty_subset _) (supportsKey hx) hm
  exact ⟨rev.safe.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl),
    rev.safe'.validRuns (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl), rev.shows,
    Context.stuck_back hypotheses (fun _ _ _ _ ha hp => (square (keyKnown ha) hp).2.2)
      (Finset.empty_subset _) (supportsKey hx) hm⟩

theorem deadForward (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D) :
    ShowsStuckS machine sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked ()) p :=
  Context.stuck_map hypotheses (fun _ _ _ _ ha hp => (square (keyKnown ha) hp).2.1)
    (Finset.empty_subset _) (supportsKey hx) hm

theorem divAtAgreement {E : Pool.Env ℤ World Formula Unit} [MulAction (FinPerm ℤ) E.Q]
    {T t o q q'} (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries ℤ) D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger linked x) p o) (E.part q)) :
    DivAt machine sem E D (Cfg.one T t (Tree.dagger linked x) p o) q q' ↔
      DivAt machine sem E D (Cfg.one T t (Tree.dagger ranked ()) p o) q q' := by
  have hf' := (fits_one_iff (c' := Tree.dagger ranked ())).1 hf
  have ho : StopOk sem (fun _ => ∅) o := by
    cases o
    · exact fun _ => rfl
    · exact fun _ => Set.empty_subset _
  constructor
  · rintro ⟨_, _, hr, _⟩
    have hc := (finiteAgreement hx hm).1.covers E D q t T o subset_rfl hs ho hf q' ⟨_, _, hr⟩
    obtain ⟨_, hi⟩ := hm.1
    exact divergesAtCovered (b := false) (k := 0) hi hf' hc
  · exact (reverseRuns hx hm).shows.divAt E D q t T o subset_rfl hs ho hf' q'

end Proofs

end SSA.Refinement.Uniform
