module

public import Silmaril.Formats.Dasl.Object.Format.Defs
public import Silmaril.Formats.Dasl.Object.Thms
public import Silmaril.Formats.Parser.Per.Thms

public section

namespace Silmaril.Proofs.Formats.Dasl.Object.Format

open Silmaril.Formats.Dasl Silmaril.Formats.Parser

/-- Along a surjective carrier map, every chain in the target lifts. -/
private theorem per_precomp_of_surjective {S S' A : Type} {σ : S' → S} (hσ : Function.Surjective σ)
    {T : ParseAST S A} {s t : S'} (h : ParseAST.per T (σ s) (σ t)) :
    ParseAST.per (ParseAST.precomp σ T) s t := by
  suffices key : ∀ w, ParseAST.per T (σ s) w → ∀ t, σ t = w → ParseAST.per (ParseAST.precomp σ T) s t from
    key _ h t rfl
  intro w hw
  unfold ParseAST.per at hw
  induction hw with
  | single hsw =>
    rintro t rfl
    obtain ⟨a, h1, h2⟩ := hsw
    exact .single ⟨a, h1, h2⟩
  | @tail u w _ huw ih =>
    rintro t rfl
    obtain ⟨u', hu⟩ := hσ u
    obtain ⟨a, h1, h2⟩ := huw
    exact .tail (ih u' hu) ⟨a, show T (σ u') a from hu ▸ h1, h2⟩

theorem erase_surjective {Name : Type} [Nonempty Name] : Function.Surjective (NamedObject.erase (Name := Name)) :=
  fun object => ⟨object.toUnit.rename fun _ => Classical.arbitrary Name, by simp⟩

theorem per_ofValueParser {Name : Type} (X : ValueObject.ParserFormat) (left right : NamedObject Name) :
    ParseAST.per (ParseAST.precomp NamedObject.erase X.rel) left right ↔
      ParseAST.per X.rel left.erase right.erase := by
  have : Nonempty Name := by cases left <;> exact ⟨‹Name›⟩
  exact ⟨ParseAST.per_precomp, per_precomp_of_surjective erase_surjective⟩

end Silmaril.Proofs.Formats.Dasl.Object.Format
