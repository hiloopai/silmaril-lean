module

public import Silmaril.Formats.Email.Category.Dasl
public import Silmaril.Formats.Email.Profile.Thms

public section

namespace Silmaril.Formats.Email

open CategoryTheory

namespace Parser

universe u

variable {p q r : Parser.{u}}

@[simp] theorem id_transport (x : p.Input) : Hom.transport (𝟙 p) x = some x := rfl
@[simp] theorem id_project (y : p.Output) : Hom.project (𝟙 p) y = y := rfl

@[simp] theorem comp_transport (f : p ⟶ q) (g : q ⟶ r) (x : p.Input) :
    (f ≫ g).transport x = (f.transport x).bind g.transport := rfl

@[simp] theorem comp_project (f : p ⟶ q) (g : q ⟶ r) (y : p.Output) :
    (f ≫ g).project y = g.project (f.project y) := rfl

end Parser

namespace Dasl

/-- Successful certification keeps the input byte-for-byte and witnesses a successful paired decode. -/
theorem certifyPair_sound {block : ByteArray} {certified : ProjectableBlock}
    (h : certifyPair? block = some certified) :
    certified.val = block ∧ ∃ both, pairedParser.parse block = some both := by
  unfold certifyPair? at h
  split at h
  · contradiction
  · split at h
    · cases h
      exact ⟨rfl, ⟨_, by assumption⟩⟩
    · contradiction

/-- The certificate does not change the decoding result. -/
theorem projectable_parse (block : ProjectableBlock) :
    projectableParser.parse block = pairedParser.parse block.val := rfl

theorem rawLink_to_parsed_impossible : IsEmpty (rawLinkParser ⟶ parsedParser) :=
  ⟨fun f => Retention.parsed_not_le_rawLink f.profile_le⟩

theorem parsed_to_rawLink_impossible : IsEmpty (parsedParser ⟶ rawLinkParser) :=
  ⟨fun f => Retention.rawLink_not_le_parsed f.profile_le⟩

/-- Dropping the parsed field preserves exactly the same resolver-backed source
observation. A successful link decode alone does not establish this predicate. -/
theorem rawProjection_exactSource (both : WithRaw) (read : RawReader) (bytes : ByteArray) :
    (Object.bare (toRawLink.project both)).ExactSource read bytes ↔
      (Object.parsedRaw both).ExactSource read bytes := Iff.rfl

/-- LF normalization is not injective even on tiny text bodies. -/
theorem lf_normalization_lossy : ¬ Function.Injective (BodyPolicy.apply .lf) :=
  fun inj => (by decide : "\r\n" ≠ "\n") (inj (show BodyPolicy.apply .lf "\r\n" = _ from rfl))

/-- A composite can accept a canonical paired block as a bare object, then
forget even the retained link. The square is checked on every source success. -/
theorem pairedToAcceptance_success {b : ProjectableBlock} {both : WithRaw}
    (h : projectableParser.parse b = some both) :
    ((toRawLink ≫ rawLinkParser.toAcceptance).transport b).bind rawLinkParser.acceptance.parse =
      some ⟨()⟩ := (toRawLink ≫ rawLinkParser.toAcceptance).preserves h

end Dasl

namespace Eml

/-- The existing deterministic modern ASCII EML hook, including its projection
into the CAS-facing semantic message struct. This is not a recursive MIME parser. -/
@[expose] def plainParser : Parser := ⟨ByteArray, Dasl.Mail, .parsed, hook.mail?⟩

theorem plainParser_sound {src : ByteArray} {m : Dasl.Mail} (h : plainParser.parse src = some m) :
    ∃ r, Reads {} src.data.toList (.plain r) ∧ project? r = some m := hook_sound h

theorem plainParser_accepts_strict {src : ByteArray} {m : Dasl.Mail}
    (h : plainParser.parse src = some m) : src.data.toList ∈ SyntaxLanguage.strict {} :=
  let ⟨r, hr, _⟩ := plainParser_sound h
  ⟨.plain r, hr⟩

/-- Relate a stored pair to the EML parser through a checked raw resolver.
Wire decoding itself does not guarantee semantic faithfulness. -/
theorem paired_faithful_iff {both : Dasl.WithRaw} {read : Dasl.RawReader} :
    both.Faithful read hook.parses ↔
      ∃ bytes m, read both.raw = some bytes ∧ both.raw.Integrity bytes ∧
        plainParser.parse bytes = some m ∧
        Dasl.Parsed.project both.parsed.metadata.detail both.parsed.bodyPolicy m = both.parsed :=
  Dasl.WithRaw.faithful_iff

end Eml
end Silmaril.Formats.Email
