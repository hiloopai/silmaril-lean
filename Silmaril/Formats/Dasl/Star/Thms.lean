module

public import Silmaril.Formats.Dasl.Star.Defs
public import Silmaril.Formats.Dasl.Car.Defs
import Silmaril.Proofs.Formats.Dasl.Star.Codec
import Silmaril.Proofs.Formats.Dasl.Star.Car

/-!
# STAR: the codec theorems

* `parseWith?_renderWith?`: what the renderer emits parses back to the same archive, so pair
  order, duplicate keys and empty keys or values all survive;
* `renderWith?_parseWith?`: every accepted byte string is the rendering of its archive. With the
  first theorem this makes STAR deterministic and its encoding unique (`parseWith?_injective`,
  `renderWith?_injective`): there is one minimal spelling of each length and one DRISL encoding
  of the metadata;
* `renderWith?_isSome_iff`: rendering needs only valid metadata and lengths below `2 ^ 63`;
  keys and values are otherwise unconstrained;
* `parseWith?_metadataOk`: accepted metadata is allowed DRISL with a text `$type`;
* `parseWith?_append`: nothing may follow the terminating byte;
* `car_parse?_magic`: no CAR file, under any CAR format, starts with STAR's magic;
* `parseLimited?_default`, `parseLimited?_eq`: parser limits are optional and only reject.
-/

public section

namespace Silmaril.Formats.Dasl.Star

open Silmaril.Formats.Cbor

variable {profile : Drisl.Profile}

/-- Rendering then parsing gives the archive back. -/
theorem parseWith?_renderWith? {archive : Archive} {bytes : Bytes}
    (rendered : renderWith? profile archive = some bytes) :
    parseWith? profile bytes = .ok archive :=
  Proofs.Formats.Dasl.Star.parseWith?_renderWith? rendered

/-- Every accepted byte string is the rendering of what it parses to. -/
theorem renderWith?_parseWith? {bytes : Bytes} {archive : Archive}
    (parsed : parseWith? profile bytes = .ok archive) :
    renderWith? profile archive = some bytes :=
  Proofs.Formats.Dasl.Star.renderWith?_parseWith? parsed

/-- Two byte strings that parse to the same archive are equal. -/
theorem parseWith?_injective {bytes bytes' : Bytes} {archive : Archive}
    (parsed : parseWith? profile bytes = .ok archive)
    (parsed' : parseWith? profile bytes' = .ok archive) : bytes = bytes' :=
  Option.some.inj ((renderWith?_parseWith? parsed).symm.trans (renderWith?_parseWith? parsed'))

/-- Two archives with the same rendering are equal: in particular, reordering the pairs of an
archive changes its bytes unless the order is unchanged. -/
theorem renderWith?_injective {archive archive' : Archive} {bytes : Bytes}
    (rendered : renderWith? profile archive = some bytes)
    (rendered' : renderWith? profile archive' = some bytes) : archive = archive' := by
  have := (parseWith?_renderWith? rendered).symm.trans (parseWith?_renderWith? rendered')
  cases this; rfl

/-- What can be rendered: metadata the profile allows with a text `$type`, and lengths that fit
a nine-byte varint. Empty, duplicate and unsorted keys are all allowed. -/
theorem renderWith?_isSome_iff {archive : Archive} :
    (renderWith? profile archive).isSome ↔
      metadataOk profile archive.metadata = true ∧ archive.metadata.encode.length < 2 ^ 63 ∧
        ∀ pair ∈ archive.pairs, pair.key.length < 2 ^ 63 ∧ pair.value.length < 2 ^ 63 :=
  Proofs.Formats.Dasl.Star.renderWith?_isSome_iff

/-- Accepted metadata is allowed DRISL with a text `$type`. -/
theorem parseWith?_metadataOk {bytes : Bytes} {archive : Archive}
    (parsed : parseWith? profile bytes = .ok archive) :
    metadataOk profile archive.metadata = true ∧ (archive.type?).isSome := by
  obtain ⟨_, _, ok, _⟩ := Proofs.Formats.Dasl.Star.parseWith?_eq parsed
  simp only [metadataOk, Bool.and_eq_true] at ok
  exact ⟨by simp [metadataOk, ok.1, ok.2], ok.2⟩

/-- No bytes may follow the terminating `00`. -/
theorem parseWith?_append {bytes : Bytes} {archive : Archive}
    (parsed : parseWith? profile bytes = .ok archive) {extra : Bytes} (nonempty : extra ≠ [])
    (other : Archive) : parseWith? profile (bytes ++ extra) ≠ .ok other :=
  Proofs.Formats.Dasl.Star.parseWith?_append parsed nonempty other

/-- The streaming step on a rendered pair reads exactly that pair. -/
theorem step?_renderPair {pair : Pair} {chunk : Bytes} (rest : Bytes)
    (rendered : renderPair? pair = some chunk) :
    step? (chunk ++ rest) = .ok (some (pair, rest)) :=
  Proofs.Formats.Dasl.Star.step?_renderPair rest rendered

/-- STAR's magic bytes are distinct from the first bytes of every CAR file. -/
theorem car_parse?_magic {Link : Type} (format : Silmaril.Formats.Car.Format Link)
    (rest : Bytes) : Silmaril.Formats.Car.parse? format (magic ++ rest) = none :=
  Proofs.Formats.Dasl.Star.car_parse?_magic format rest

/-- Without limits, the limited parser is the parser. -/
theorem parseLimited?_default (bytes : Bytes) :
    parseLimited? profile {} bytes = parseWith? profile bytes :=
  Proofs.Formats.Dasl.Star.parseLimited?_default profile bytes

/-- Limits only reject: an accepted archive is the parser's archive, within the limits. -/
theorem parseLimited?_eq {limits : Limits} {bytes : Bytes} {archive : Archive}
    (parsed : parseLimited? profile limits bytes = .ok archive) :
    parseWith? profile bytes = .ok archive ∧ archive.withinLimits limits = true :=
  Proofs.Formats.Dasl.Star.parseLimited?_eq parsed

/-- DASL CAR files never start with STAR's magic. -/
theorem daslCar_parse?_magic (rest : Bytes) :
    Silmaril.Formats.Dasl.Car.parse? (magic ++ rest) = none :=
  car_parse?_magic _ rest

end Silmaril.Formats.Dasl.Star

end
