module

public import Silmaril.Formats.Multibase.Defs
import Silmaril.Proofs.Formats.Multibase.Exact

public section

namespace Silmaril.Multibase

/-- Each code point appears at most once in the pinned registry. -/
theorem registry_codes_nodup : (registry.map Entry.code).Nodup := by decide

/-- The registry assigns each supported profile to exactly its own prefix. -/
theorem lookup_supported_iff {code : Char} {profile : Profile} :
    (∃ name status, lookup code = some (.supported profile name status)) ↔
      code = profile.code :=
  Proofs.Formats.Multibase.lookup_supported_iff

/-- Payload acceptance is exactly the selected codec's canonical encoder image. -/
theorem Profile.decodePayload?_eq_some_iff (profile : Profile) {text : String}
    {bytes : List UInt8} :
    profile.decodePayload? text = some bytes ↔ profile.encodePayload bytes = text :=
  Proofs.Formats.Multibase.decodePayload?_eq_some_iff profile

/-- Every byte list round-trips under every supported profile, with its profile preserved. -/
@[simp] theorem decode_encode (profile : Profile) (bytes : List UInt8) :
    decode (encode profile bytes) = .ok (profile, bytes) :=
  Proofs.Formats.Multibase.decode_encode profile bytes

/-- The whole input, including its prefix, must be the canonical encoding of the result. -/
theorem decode_eq_ok_iff {text : String} {profile : Profile} {bytes : List UInt8} :
    decode text = .ok (profile, bytes) ↔ encode profile bytes = text :=
  Proofs.Formats.Multibase.decode_eq_ok_iff

end Silmaril.Multibase
