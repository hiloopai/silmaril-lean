module

public import Silmaril.SSA.LocalPoolUniformity.Defs
import Silmaril.Proofs.SSA.LocalPoolUniformity.Comparison

/-! Locality does not restore uniformity of marked infinite pool runs.
Both machines use the same real instructions. See the Labels header for
the instance with typed label terms. -/

@[expose] public section

namespace SSA.LocalPoolUniformity

open SSA Nom SepAlg SSA.Pool Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {D : Finset ℤ} {x : ℤ} {p : Share}

theorem equivSem (π : FinPerm ℤ) (f : Formula) (p : Share) (h : p ∈ sem f) :
    π • p ∈ sem (π • f) := Proofs.equivSem π f p h

theorem precise (f : Formula) : Precise sem f := Proofs.precise f

theorem suppInitial : supp (𝔸 := ℤ) initial = ∅ := Proofs.suppInitial

theorem initialEntry : ((0 : ℤ), initial) ∈ Machine.namesPost (entries _) {0} :=
  ⟨⟨0, rfl⟩, by simp [suppInitial]⟩

theorem startObserver : Start observer {0} Tbl.nil 0 initial none 0 := Proofs.startObserver

theorem fitsObserver (c : Code Unit) : Fits sem (start c) (observer.part 0) :=
  ⟨_, Proofs.startFit c⟩

/-- The full round equation holds at every supported entry. -/
theorem square (m : Mode) (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Equiv (engine m) sem D (projected x) (ranked (forget x)) p :=
  Proofs.square x hx hm

/-- An actual infinite run of marked quiet moves. -/
theorem linkedInfs (m : Mode) :
    Infs (engine m) sem observer {0} (start (Tree.dagger linked 0)) 0 :=
  Proofs.linkedInfs m

/-- No schedule of the ranked loop can validate infinitely many prefixes. -/
theorem rankedNoInfs (m : Mode) :
    ¬ Infs (engine m) sem observer {0} (start (Tree.dagger ranked ())) 0 :=
  Proofs.rankedNoInfs m

/-- Either loop can keep stepping forever with checkpoint zero. -/
theorem bothDivAt (m : Mode) :
    DivAt (engine m) sem observer {0} (start (Tree.dagger linked 0)) 0 0 ∧
      DivAt (engine m) sem observer {0} (start (Tree.dagger ranked ())) 0 0 :=
  ⟨Proofs.divergesAtCovered (b := true) (k := 0) rfl (fitsObserver _) ⟨_, _, .refl _⟩,
    Proofs.divergesAtCovered (b := false) (k := 0) rfl (fitsObserver _) ⟨_, _, .refl _⟩⟩

/-- All the standing pool hypotheses, with no fixed names. -/
theorem hypotheses (m : Mode) :
    UnifHyp (engine m) sem (Machine.namesPost (entries _)) (Machine.namesPost (entries _))
      ∅ linked ranked forget :=
  Proofs.hypotheses m

/-- The base invariant has empty support for both state spaces. -/
theorem entriesSupported (X : Type) [Nominal ℤ X] (s : Set ℤ) : Supports s (entries X) := by
  apply supports_set
  rintro π _ e ⟨i, hi⟩
  exact ⟨i, (congrArg (π • ·) hi).trans (Proofs.renameClock π i)⟩

/-- No finite set of parameters compensates for the erased key. -/
theorem notKeepsNames (sd : Finset ℤ) : ¬ KeepsNames sd (entries _) forget :=
  Proofs.notKeepsNames sd

/-- Termination and finite coverage agree at every entry. -/
theorem finiteAgreement (m : Mode) (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    ShowsFinS (engine m) sem (fun _ => ∅) D (Tree.dagger linked x) (Tree.dagger ranked ()) p ∧
      ShowsFinS (engine m) sem (fun _ => ∅) D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  Proofs.finiteAgreement m hx hm

/-- Both loops can reach every finite checkpoint of the separating observer. -/
theorem everyCheckpoint (m : Mode) (n : ℕ) :
    Covers (engine m) sem observer {0} (start (Tree.dagger linked 0)) 0 n ∧
      Covers (engine m) sem observer {0} (start (Tree.dagger ranked ())) 0 n :=
  let hc := Proofs.linkedCovers m n
  ⟨hc, (finiteAgreement m (Finset.mem_singleton_self _) initialEntry).1.covers observer
    _ _ _ _ _ subset_rfl startObserver (fun _ => rfl) (fitsObserver _) n hc⟩

/-- The mapped loop refines the original at every entry. -/
theorem reverseLe (m : Mode) (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    Pool.Le (engine m) sem D (Tree.dagger ranked ()) (Tree.dagger linked x) p :=
  Proofs.reverseLe m hx hm

/-- Divergence at any specified state agrees beside every named environment. -/
theorem divAtAgreement (m : Mode) {E : Pool.Env ℤ World Formula Unit} [MulAction (FinPerm ℤ) E.Q]
    {T t o q q'} (hx : x ∈ D) (hm : (x, p) ∈ Machine.namesPost (entries _) D)
    (hs : Start E D T t p o q) (hf : Fits sem (Cfg.one T t (Tree.dagger linked x) p o) (E.part q)) :
    DivAt (engine m) sem E D (Cfg.one T t (Tree.dagger linked x) p o) q q' ↔
      DivAt (engine m) sem E D (Cfg.one T t (Tree.dagger ranked ()) p o) q q' :=
  Proofs.divAtAgreement m hx hm hs hf

/-- Forward inclusion fails solely on the marked observation. -/
theorem notLe (m : Mode) :
    ¬ Pool.Le (engine m) sem {0} (Tree.dagger linked 0) (Tree.dagger ranked ()) initial :=
  Proofs.notLe m

end SSA.LocalPoolUniformity
