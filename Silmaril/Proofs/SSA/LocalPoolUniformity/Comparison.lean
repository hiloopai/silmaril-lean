module

public import Silmaril.Proofs.SSA.LocalPoolUniformity.Square
public import Silmaril.Proofs.SSA.LocalPoolUniformity.Chain
public import Silmaril.Proofs.SSA.LocalPoolUniformity.Descent
import Silmaril.SSA.Krishnaswami.Conc.Valid.Thms

/-! Apply Neel Krishnaswami's positive uniformity results and isolate the
one observation that fails to transfer. -/

public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool
open scoped ProdAlg Pool.PoolTraces.Uniformity

variable {D : Finset ℤ} {x : ℤ} {p : Share}

theorem keyKnown (h : Supports (↑D : Set ℤ) (Tree.ret x : Code ℤ)) : x ∈ D :=
  (Ref.supp_of_supports_ret h) (by simp [supp_name])

theorem hypotheses (m : Mode) :
    UnifHyp (engine m) sem (Machine.namesPost (entries _)) (Machine.namesPost (entries _))
      ∅ linked ranked forget where
  hW := w1
  hM := enginePers m
  hE := engineEquivariant m
  hI := engineNoInvent m
  hsem := equivSem
  hJ := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩
  hJ' := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩
  hcs := linkedSupp
  hcs' := rankedSupp
  hτs := fun _ _ _ => rfl
  hc := fun _ _ _ _ hx hm => linkedSafe _ (keyKnown hx) hm
  hc' := fun _ _ _ _ _ hm => rankedSafe _ hm
  hτJ := fun _ _ _ h => h

theorem notKeepsNames (sd : Finset ℤ) : ¬ KeepsNames sd (entries _) forget := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset sd
  intro h
  have hx := h l initial ⟨0, rfl⟩
  have hu : supp (𝔸 := ℤ) (forget l) = ∅ :=
    Finset.subset_empty.1 (supp_subset fun _ _ => rfl)
  rw [supp_name, hu, suppInitial, Finset.union_empty, Finset.union_empty] at hx
  exact hl (hx (Finset.mem_singleton_self _))

theorem notLe (m : Mode) :
    ¬ Pool.Le (engine m) sem {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  fun h => rankedNoInfs m (h.shows.infs observer _ _ _ _ _ subset_rfl startObserver
    (fun _ => rfl) ⟨_, startFit _⟩ (linkedInfs m))

theorem finiteAgreement (m : Mode) (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    ShowsFinS (engine m) sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked ()) p ∧
      ShowsFinS (engine m) sem (fun _ => ∅) D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  showsFin_unif_equiv (hypotheses m) (fun _ _ _ _ ha hp => square _ (keyKnown ha) hp)
    (Finset.empty_subset _) (fun π h => (Tree.smul_ret π _).trans (congrArg Tree.ret (h _ hx))) hm

theorem reverseLe (m : Mode) (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Le (engine m) sem D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  Le.unif' (hypotheses m) (fun _ _ _ _ ha hp => (square _ (keyKnown ha) hp).2)
    (Finset.empty_subset _) (fun π h => (Tree.smul_ret π _).trans (congrArg Tree.ret (h _ hx))) hm

theorem divAtAgreement (m : Mode) {E : Pool.Env ℤ World Formula Unit} [MulAction (FinPerm ℤ) E.Q]
    {T t o q q'} (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger linked x) p o) (E.part q)) :
    DivAt (engine m) sem E D (Cfg.one T t (Tree.dagger linked x) p o) q q' ↔
      DivAt (engine m) sem E D (Cfg.one T t (Tree.dagger ranked ()) p o) q q' := by
  have hf' := (fits_one_iff (c' := Tree.dagger ranked ())).1 hf
  have ho : StopOk sem (fun _ => ∅) o := by
    cases o
    · exact fun _ => rfl
    · exact fun _ => Set.empty_subset _
  constructor
  · rintro ⟨_, _, hr, _⟩
    have hc := (finiteAgreement m hx hm).1.covers E D q t T o subset_rfl hs ho hf q' ⟨_, _, hr⟩
    obtain ⟨_, hi⟩ := hm.1
    exact divergesAtCovered (b := false) (k := 0) hi hf' hc
  · exact (reverseLe m hx hm).shows.divAt E D q t T o subset_rfl hs ho hf' q'

end SSA.LocalPoolUniformity.Proofs
