module

import Silmaril.Formats.Email
import Silmaril.Formats.Email.Dasl.Examples

open CategoryTheory Silmaril.Formats.Email Silmaril.Formats.Email.Dasl

-- These use existing, independent CBOR vectors rather than manufacturing a
-- paired object by parsing EML in the category adapter.
#guard pairedParser.parse Examples.pairedBytes.toByteArray = some Examples.both
#guard rawLinkParser.parse Examples.bareBlock = some Examples.key
#guard parsedParser.parse (Examples.simpleBytes [0]).toByteArray = some Examples.simple
#guard (rawLinkParser.parse Examples.pairedBytes.toByteArray).isNone
#guard (parsedParser.parse Examples.bareBlock).isNone
#guard (certifyPair? Examples.bareBlock).isNone

#guard (do
  let b ← certifyPair? Examples.pairedBytes.toByteArray
  let bare ← toRawLink.transport b
  let parsed ← (toParsed.transport b).bind parsedParser.parse
  let _ ← ((toRawLink ≫ rawLinkParser.toAcceptance).transport b).bind rawLinkParser.acceptance.parse
  return decide (bare = Examples.bareBlock ∧ parsed = Examples.structured)) = some true

#guard (Eml.plainParser.parse Examples.original).isSome
