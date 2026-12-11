module
public import Silmaril.Logic.Lem.Elaboration.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Mly.Thms
public import Mathlib.Data.List.Forall2
import Silmaril.Logic.Lem.Reconstruction.Source.Thms

/-! # Numbered source grammars of an existing linked development

The batch follows the caller's source order, even when dependencies
require a different link order. No trust in the declaration hooks or
additional parsing run is needed for the syntax guarantee.
-/

public section
namespace Silmaril.Logic.Lem.Elaboration
open Surface.Parser.Certificate

private theorem fileGrammar_numbered {s f} : Reconstruction.FileGrammar s f ↔ Selected grammar s f :=
  Surface.parseFileNamed_source_iff.symm.trans parseFileNamed_selected_iff

/-- All original inputs and located files correspond in order. -/
theorem parseSources_numbered_iff {ss fs} :
    parseSources ss = .ok fs ↔ List.Forall₂ (Selected grammar) ss fs := by
  rw [Reconstruction.parseSources_iff]
  exact ⟨List.Forall₂.imp (fun _ _ => fileGrammar_numbered.mp), List.Forall₂.imp (fun _ _ => fileGrammar_numbered.mpr)⟩

theorem parseSources_recorded_iff {ss fs d text} (h : Mly.Records d text) :
    parseSources ss = .ok fs ↔ List.Forall₂ (Selected (d.rows.map Prod.fst).toArray) ss fs := by
  rw [h.numbered, parseSources_numbered_iff]

theorem SourceDevelopment.numbered {t ss} (d : SourceDevelopment t ss) :
    List.Forall₂ (Selected grammar) ss d.inputs :=
  parseSources_numbered_iff.mp d.parsed

theorem SourceDevelopmentWith.numbered {r D ss} (d : SourceDevelopmentWith r D ss) :
    List.Forall₂ (Selected grammar) ss d.inputs :=
  parseSources_numbered_iff.mp d.parsed

end Silmaril.Logic.Lem.Elaboration
