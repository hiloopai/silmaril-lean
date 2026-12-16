module

public import Silmaril.SSA.SeparationInstitution.ReleaseAcquire.Spin.Defs

public section

namespace Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.CAS

open _root_.SSA _root_.SSA.Nom _root_.SSA.SepAlg _root_.SSA.RAModelBridge
open Silmaril.SSA.SeparationInstitution Silmaril.SSA.SeparationInstitution.ReleaseAcquire.CAS

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c : Spin.State A X} {g : Heap A} {Q : Set (X × Heap A)}

theorem advancing_iff : AdvancingDivergence root c ↔ Diverges root c.decode := by
  constructor
  · rintro ⟨K, hc, next⟩
    refine ⟨fun d => ∃ e, K e ∧ e.decode = d, ⟨c, hc, rfl⟩, ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    rcases next d hd with bot | ⟨B, e, step, he⟩
    · exact .inl bot
    · exact .inr ⟨B, e.decode, Spin.advance_project step, e, he, rfl⟩
  · rintro ⟨K, hc, next⟩
    refine ⟨fun d => K d.decode, hc, ?_⟩
    intro d hd
    rcases next _ hd with bot | ⟨B, e, step, he⟩
    · exact .inl bot
    · obtain ⟨f, hf, rfl⟩ := Spin.advance_realize step
      exact .inr ⟨B, f, hf, he⟩

theorem partial_iff : Partial root c g Q ↔ Correct root c.decode g Q := by
  constructor
  · rintro ⟨cert, safe, post⟩
    refine ⟨cert, fun hf => safe (Spin.faults_iff.mpr hf), ?_⟩
    intro B x e he
    obtain ⟨d, hd, rfl⟩ := Spin.exits_iff.mpr he
    exact post B x d hd
  · exact fun ht => ⟨ht.certified, Spin.correct ht⟩

theorem total_iff : result .tot root c g Q ↔ Total root c.decode g Q := by
  constructor
  · rintro ⟨hc, finite, pref⟩
    refine ⟨partial_iff.mp hc, fun hd => finite (advancing_iff.mpr hd), ?_, ?_⟩
    · intro B e he
      obtain ⟨d, hd, rfl⟩ := Spin.run_iff.mpr he
      exact (pref B d hd).1
    · intro B e he
      obtain ⟨d, hd, rfl⟩ := Spin.run_iff.mpr he
      obtain ⟨B', x, f, hf⟩ := (pref B d hd).2
      exact ⟨B', x, f.decode, Spin.exits_iff.mp ⟨f, hf, rfl⟩⟩
  · intro ht
    exact ⟨partial_iff.mpr ht.toCorrect, fun hd => ht.finite (advancing_iff.mp hd),
      fun B d hd => ⟨ht.unblocked B _ (Spin.run_project hd), Spin.completion ht hd⟩⟩

theorem execution_eq (μ : Mode) (names : Finset A) :
    execution (X := X) μ names = Silmaril.SSA.SeparationInstitution.ReleaseAcquire.execution μ names := by
  funext s t p q
  unfold execution Silmaril.SSA.SeparationInstitution.ReleaseAcquire.execution
  cases μ
  · simp only [result, partial_iff, Spin.decode_encode, Silmaril.SSA.SeparationInstitution.ReleaseAcquire.result]
  · simp only [total_iff, Spin.decode_encode, Silmaril.SSA.SeparationInstitution.ReleaseAcquire.result]

end Silmaril.Proofs.SSA.SeparationInstitution.ReleaseAcquire.CAS
