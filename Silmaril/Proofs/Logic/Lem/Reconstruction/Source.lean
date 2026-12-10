module

public import Silmaril.Logic.Lem.Reconstruction.Source.Defs
public import Silmaril.Logic.Lem.Reconstruction.Thms
public import Silmaril.Logic.Lem.Surface.Parser.Program.Thms

/-! # Compose the mixed file grammar with independent typing -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Proofs
open Elaboration

theorem grammar {ss fs} : parseSources ss = .ok fs ↔ List.Forall₂ FileGrammar ss fs := by
  induction ss generalizing fs with
  | nil =>
    constructor
    · intro h; cases Except.ok.inj h; exact .nil
    · intro h; cases h; rfl
  | cons src ss ih =>
    obtain ⟨name, text⟩ := src
    rw [parseSources, List.mapM_cons, ← parseSources.eq_1]
    dsimp only
    constructor
    · intro h
      cases hf : Surface.parseFileNamed name text with
      | error => rw [hf] at h; cases h
      | ok f =>
        cases ht : parseSources ss with
        | error => rw [hf, ht] at h; cases h
        | ok rest =>
          rw [hf, ht] at h
          cases Except.ok.inj h
          exact .cons (Surface.parseFileNamed_grammar.mp hf) (ih.mp ht)
    · intro h
      cases h with
      | cons hf ht =>
        rw [Surface.parseFileNamed_grammar.mpr hf, ih.mpr ht]
        rfl

theorem source_iff {r D ss} (b : Batch [] (World.start r D)) :
    b.FromSource r.target ss ↔ ∃! d : SourceDevelopmentWith r D ss, eraseBuild d.development = b := by
  constructor
  · rintro ⟨fs, syntaxOk, h⟩
    have parsed := grammar.mpr syntaxOk
    refine ⟨⟨fs, parsed, b.recover h⟩, b.erase_recover h, ?_⟩
    rintro ⟨gs, hp, a⟩ eq
    cases Except.ok.inj (hp.symm.trans parsed)
    exact congrArg (SourceDevelopmentWith.mk _ _) (eraseBuild_injective (eq.trans (b.erase_recover h).symm))
  · rintro ⟨d, rfl, _⟩
    exact ⟨_, grammar.mp d.parsed, build_typed d.development⟩

end Silmaril.Logic.Lem.Reconstruction.Proofs
