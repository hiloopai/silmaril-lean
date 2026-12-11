module

public import Silmaril.Logic.Lem.Reconstruction.Source.Defs
public import Silmaril.Logic.Lem.Reconstruction.Thms
import Silmaril.Proofs.Logic.Lem.Reconstruction.Source

/-! # From source grammar to exact recovery of a development -/

public section
namespace Silmaril.Logic.Lem.Reconstruction
open Elaboration

theorem parseSources_iff {ss fs} : parseSources ss = .ok fs ↔ List.Forall₂ FileGrammar ss fs :=
  Proofs.grammar

/-- Applies also to an independently checked suffix over existing imports. -/
theorem Batch.fromSource_iff {t reg w ss} (b : Batch reg w) :
    b.FromSource t ss ↔ ∃ fs, parseSources ss = .ok fs ∧
      ∃! a : Build t reg w fs, eraseBuild a = b := by
  simp only [FromSource, ← parseSources_iff, typed_iff, ExistsUnique]

/-- The character grammar, mixed declaration grammar and extrinsic typing determine
a unique source development **for the given candidate**. This does not
say the linker finds it, or that there is only one candidate. -/
theorem Batch.source_iff {r D ss} (b : Batch [] (World.start r D)) :
    b.FromSource r.target ss ↔ ∃! d : SourceDevelopmentWith r D ss, eraseBuild d.development = b :=
  Proofs.source_iff b

end Silmaril.Logic.Lem.Reconstruction
