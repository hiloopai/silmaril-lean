module

public import Silmaril.SSA.Refinement.Observations.Defs

/-! New proofs for Neel Krishnaswami’s *ssa-v2*, `notes/concurrent/refinement.md` §4.1.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.Observations.Proofs

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}

variable {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  {s D : Finset A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}
  {σ : Cfg A S W F X} {T : Tbl A W F} {t : A} {o : Option F} {x : X}

theorem trans {c'' : Tree (thrSigF A F S).R X}
    (h : Order M sem tests Sp s c c' p) (k : Order M sem tests Sp s c' c'' p) :
    Order M sem tests Sp s c c'' p := by
  refine ⟨h.base.trans k.base, ?_⟩
  intro E _ D q t T o hd hk ho hf P hP q' hx
  exact k.extra E D q t T o hd hk ho (fits_one_iff.mp hf) P hP q'
    (h.extra E D q t T o hd hk ho hf P hP q' hx)

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem dead_laws : Factors ({dead} : Set (Test A S W F X)) ∧
    Separates ({dead} : Set (Test A S W F X)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ rfl _
    exact ⟨dead, rfl, fun _ _ _ _ => Iff.rfl⟩
  · exact fun _ _ _ => ⟨dead, rfl, trivial⟩
  · rintro _ rfl _ _ _ _ _ h
    exact h

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
theorem table_laws : Factors (byTable : Set (Test A S W F X)) ∧
    Separates (byTable : Set (Test A S W F X)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨H, rfl⟩ _
    refine ⟨_, ⟨H, rfl⟩, ?_⟩
    intro σ ρ b hs
    change b ∧ H σ.toTbl ↔ b ∧ H ρ.toTbl
    rw [hs.tbl]
  · exact fun _ _ _ => ⟨_, ⟨fun _ => True, rfl⟩, trivial, trivial⟩
  · rintro _ ⟨_, rfl⟩ _ _ _ _ _ h
    exact h.1

end SSA.Refinement.Observations.Proofs
