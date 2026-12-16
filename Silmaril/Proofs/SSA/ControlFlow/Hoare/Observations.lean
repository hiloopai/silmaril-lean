module

public import Silmaril.SSA.ControlFlow.Hoare.Observations
public import Silmaril.SSA.ControlFlow.Thms

public section
namespace Silmaril.Proofs.SSA.ControlFlow.Hoare
open Silmaril.SSA.ControlFlow
open Silmaril.Semantics.Region

theorem inhabited {S L E H Y : Type*} (w : Window S L E H Y) (s : w.Start) :
    ∃ z, w.observes s.val z := by
  by_cases fin : Finishes w.system w.support s.val
  · rcases terminal_of_finishes fin s.property with ⟨es, t, path⟩ | ⟨es, t, k, path, stop⟩
    · exact ⟨some _, .inl ⟨es, t, path, rfl⟩⟩
    · exact ⟨some _, .inr ⟨es, t, k, path, stop, rfl⟩⟩
  · exact ⟨none, fin⟩

end Silmaril.Proofs.SSA.ControlFlow.Hoare
