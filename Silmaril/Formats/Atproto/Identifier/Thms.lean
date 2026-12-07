module

public import Silmaril.Formats.Atproto.Identifier.Defs
import Silmaril.Proofs.Formats.Atproto.Identifier

/-! Structural facts about the identifier syntax. The interop vectors are checked in
`Conformance`, not stated here. -/

@[expose] public section

namespace Silmaril.Formats.Atproto

open Silmaril.Proofs.Formats.Atproto.Identifier in
/-- No string is both a valid handle and a valid DID, so `AtIdentifier.parse?` is unambiguous. -/
theorem Handle.not_did {s : List Char} (handle : Handle.valid s = true) : Did.valid s = false :=
  handle_not_did handle

/-- Every valid DID starts with `did:`. -/
theorem Did.prefix {s : List Char} (valid : Did.valid s = true) :
    ∃ rest, s = 'd' :: 'i' :: 'd' :: ':' :: rest :=
  Proofs.Formats.Atproto.Identifier.did_prefix valid

theorem AtIdentifier.parse_render (identifier : AtIdentifier) :
    AtIdentifier.parse? identifier.render = some identifier :=
  Proofs.Formats.Atproto.Identifier.parse_render identifier

theorem AtIdentifier.render_of_parse {s : String} {identifier : AtIdentifier}
    (parsed : AtIdentifier.parse? s = some identifier) : identifier.render = s :=
  Proofs.Formats.Atproto.Identifier.render_of_parse parsed

/-- No authority, collection or record key contains `/`, so each is one path segment. -/
theorem AtIdentifier.no_slash (identifier : AtIdentifier) : '/' ∉ identifier.render.toList :=
  Proofs.Formats.Atproto.Identifier.no_slash_render identifier

theorem Nsid.no_slash (nsid : Nsid) : '/' ∉ nsid.val.toList :=
  Proofs.Formats.Atproto.Identifier.not_mem_of_all
    (Proofs.Formats.Atproto.Identifier.nsid_all nsid.property) (by decide)

theorem RecordKey.no_slash (rkey : RecordKey) : '/' ∉ rkey.val.toList :=
  Proofs.Formats.Atproto.Identifier.not_mem_of_all
    (Proofs.Formats.Atproto.Identifier.recordKey_all rkey.property) (by decide)

/-- Rendering and parsing restricted AT URIs are inverse: every structured URI reparses to
itself, -/
theorem AtUri.parse_render (uri : AtUri) : AtUri.parse? uri.render = some uri :=
  Proofs.Formats.Atproto.Identifier.atUri_parse_render uri

/-- and every accepted string is exactly the rendering of its parse. So `AtUri` equality is
string equality of accepted URIs; no normalization is applied by parsing. -/
theorem AtUri.render_of_parse {s : String} {uri : AtUri} (parsed : AtUri.parse? s = some uri) :
    uri.render = s :=
  Proofs.Formats.Atproto.Identifier.atUri_render_of_parse parsed

theorem AtUri.parse_eq_some_iff {s : String} {uri : AtUri} : AtUri.parse? s = some uri ↔ uri.render = s :=
  ⟨AtUri.render_of_parse, fun rendered => rendered ▸ AtUri.parse_render uri⟩

end Silmaril.Formats.Atproto
