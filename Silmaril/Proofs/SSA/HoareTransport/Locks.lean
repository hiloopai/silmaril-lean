module

public import Silmaril.SSA.HoareTransport.Scheduling

public section

namespace Silmaril.SSA.HoareTransport.Proofs

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.DeadlockOutcomes
open Logic.Hoare.Typed
open scoped Pointwise

universe u

variable {A W : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W}

private theorem unchanged {h g w : W} (j : Join h g w) :
    Outcome.exit (Res.mk (∅ : Finset A) (PUnit.unit, w)) ∈
      framed ({(PUnit.unit, h)} : Set (PUnit × W)) g := by
  refine ⟨∅, PUnit.unit, h, w, rfl, by simp, ?_, j, rfl⟩
  refine ⟨supp (𝔸 := A) (PUnit.unit, h), ?_, by simp⟩
  intro π hπ
  rw [Set.smul_set_singleton, smul_eq_of_fixes_supp hπ]

theorem locks_contract (he : M.Equivariant) (h : W) (swap : Bool) :
    let c := St.init (Locks.program swap)
    let P : Set W := {h}
    let Q : Set (PUnit × W) := {(PUnit.unit, h)}
    Plain.PartialCorrectness (scheduled M PUnit .strong) P c Q ∧
      (Plain.TotalCorrectness (scheduled M PUnit .strong) P c Q ↔ swap = false) := by
  let f := (toFair (X := PUnit) he .weak).comp (weakToStrong M)
  constructor
  · apply f.mapPartial (i := ()) (o := ()) (c := St.init (Locks.program swap))
    intro k hk g w hj a ha
    rw [Locks.program_outcomes] at ha
    rcases ha with rfl | ⟨_, rfl⟩
    · change k = h at hk; subst k
      exact Or.inr (Or.inr (unchanged hj))
    · exact Or.inl rfl
  constructor
  · intro ht
    cases swap
    · rfl
    have hb := (ht.2 h rfl emp h (join_emp h)).2.1
    apply False.elim
    apply hb
    rw [fair_locks he]
    exact Or.inr ⟨rfl, rfl⟩
  · rintro rfl
    apply f.mapTotal (i := ()) (o := ()) (c := St.init (Locks.program false))
    refine total_iff.mpr fun k hk g w hj => ?_
    change k = h at hk; subst k
    rw [Locks.program_outcomes]
    refine ⟨⟨_, Or.inl rfl⟩, ?_⟩
    rintro a (rfl | ⟨e, _⟩)
    · exact unchanged hj
    · cases e

end Silmaril.SSA.HoareTransport.Proofs
