module

public import Silmaril.Logic.Lem.Elaboration.Grammar.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.Thms

/-! # Exact grammar inputs of an independently typed Lem development -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language
open Elaboration Surface.Parser.Certificate

/-- Grammar evidence follows input order. The intrinsic file sequence
follows dependency order and erases to a permutation of these inputs. -/
theorem parses_iff {a reg g ss out u} : Parses a reg g ss out u ↔
    ∃ x : Language.Development a reg g out u, List.Forall₂ (Selected grammar) ss x.inputs := by
  simp only [Parses, parseSources_numbered_iff, linked_iff]
  exact ⟨fun ⟨_, h, x, eq⟩ => ⟨x, eq.symm ▸ h⟩, fun ⟨x, h⟩ => ⟨_, h, x, rfl⟩⟩

end Silmaril.Logic.Lem.Reconstruction.Language
