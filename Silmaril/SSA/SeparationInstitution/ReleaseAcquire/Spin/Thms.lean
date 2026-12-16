module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Spin.Defs
import Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.Spin.Comparison

/-! # Exact contract transport through private-word implementation -/

public section

namespace Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RAModelBridge

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {root : A}
  {c : Spin.State A X} {g : Heap A} {Q : Set (X × Heap A)}

theorem advancing_iff : AdvancingDivergence root c ↔ Diverges root c.decode :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.CAS.advancing_iff

theorem partial_iff : Partial root c g Q ↔ Correct root c.decode g Q :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.CAS.partial_iff

theorem total_iff : result .tot root c g Q ↔ Total root c.decode g Q :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.CAS.total_iff

theorem execution_eq (μ : Mode) (names : Finset A) :
    execution (X := X) μ names = ReleaseAcquire.execution μ names :=
  Proofs.SSA.SeparationInstitution.ReleaseAcquire.CAS.execution_eq μ names

/-- All linked signatures, sentence maps and entailments agree for
these observations of the two implementations. -/
theorem institution_eq (μ : Mode) (names : Finset A) :
    Native.institution (execution (X := X) μ names) =
      Native.institution (ReleaseAcquire.execution (X := X) μ names) :=
  congrArg Native.institution (execution_eq μ names)

theorem compiled_iff {N : Type} (f : N → (Std.thr A).Tr X) (t : N)
    (μ : Mode) (names : Finset A) (P : Set (Heap A)) :
    (Native.room (execution μ names) (Native.codeLink f)).Entails ∅
      (Native.contract (fun _ => P) t (fun _ => Native.fiber Q)) ↔ Compiled f μ names t P Q := by
  rw [execution_eq]
  rfl

/-- Start from any private representation of the abstract initial pool. -/
theorem implement {μ : Mode} {names : Finset A} {t : (Std.thr A).Tr X} {P : Set (Heap A)}
    (ht : Runs μ names t P Q) {s : Start A} {h : Heap A} (hh : h ∈ P) (ha : s.admits names h)
    (hc : c.decode = startAt s.root t s.memory) : result μ s.root c s.frame Q := by
  cases μ
  · exact partial_iff.mpr (hc.symm ▸ runs_iff.mp ht s h hh ha)
  · exact total_iff.mpr (hc.symm ▸ runs_iff.mp ht s h hh ha)

/-- The only remaining cause of divergence is a reachable failed probe. -/
theorem Progress.diverges_iff (hp : Progress root c) :
    Spin.Diverges root c ↔ ∃ B d, Spin.Run root c B d ∧ Spin.Retry root d := by
  rw [Spin.diverges_iff, ← advancing_iff, or_iff_right hp.1]

/-- Weak fairness must cover advancing turns, including message choice. -/
theorem no_fair_path {p : ℕ → Spin.State A X} {L : ℕ → Finset A}
    (ht : result .tot root (p 0) g Q)
    (hs : ∀ n, Spin.Step root (p n) (L n) (p (n + 1)))
    (fair : ∀ n, (∀ k, ∃ B d, Spin.Advance root (p (n + k)) B d) →
      ∃ k, Spin.Advance root (p (n + k)) (L (n + k)) (p (n + k + 1))) : False :=
  Spin.no_fair_path (total_iff.mp ht) hs fair

end Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS
