module

import Silmaril.Formats.Email
import Silmaril.Formats.Email.Dasl.Examples
import Silmaril.Formats.Email.Eml.Examples

open CategoryTheory Silmaril.Formats.Email Silmaril.Formats.Email.Dasl

-- These use existing, independent CBOR vectors rather than manufacturing a
-- paired object by parsing EML in the category adapter.
set_option maxRecDepth 16000

example : pairedParser.parse Examples.pairedBytes.toByteArray = some Examples.both := by decide +kernel
example : rawLinkParser.parse Examples.bareBlock = some Examples.key := by decide +kernel
example : parsedParser.parse (Examples.simpleBytes [0]).toByteArray = some Examples.simple := by decide +kernel
example : (rawLinkParser.parse Examples.pairedBytes.toByteArray).isNone := by decide +kernel
example : (parsedParser.parse Examples.bareBlock).isNone := by decide +kernel
example : (certifyPair? Examples.bareBlock).isNone := by decide +kernel
example : (certifyPair? Examples.pairedBytes.toByteArray).map Subtype.val =
    some Examples.pairedBytes.toByteArray := by decide +kernel

example : (toRawLinkNode.transport Examples.pairedBytes.toByteArray).bind rawLinkNodeParser.parse =
    some Examples.key := by decide +kernel
example : (toParsedNode.transport Examples.pairedBytes.toByteArray).bind parsedNodeParser.parse =
    some Examples.structured := by decide +kernel

example : (do
  let b ← certifyPair? Examples.pairedBytes.toByteArray
  let bare ← toRawLink.transport b
  let parsed ← (toParsed.transport b).bind parsedParser.parse
  let _ ← ((toRawLink ≫ rawLinkParser.toAcceptance).transport b).bind rawLinkParser.acceptance.parse
  return decide (bare = Examples.bareBlock ∧ parsed = Examples.structured)) = some true := by decide +kernel

example : Eml.plainParser.parse Integration.Examples.original = some Integration.Examples.mail :=
  Eml.Examples.original_parses
