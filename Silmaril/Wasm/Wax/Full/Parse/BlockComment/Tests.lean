module

public import Silmaril.Wasm.Wax.Full.Parse.BlockComment.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests

namespace Silmaril.Wasm.Wax.Full.Parse.BlockComment.Tests

/-- Nested multibyte trivia before the name, then an empty comment at EOF. -/
public theorem field : parseString "#![/*π/*🦊*/**/Z]/**/" = .ok
    [⟨.moduleAnnotation [{name := "Z", value := none, guard := none, span := ⟨0,20⟩}],
      ⟨0,20⟩⟩] :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests.field

public theorem unclosed : parseBytes ";/*π/**/".toUTF8 =
    .error ⟨⟨9,9⟩, "Malformed comment."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests.unclosed

/-- Quotes inside a comment do not shield the nested opener. -/
public theorem quotedOpener : parseString "/*\"/*\"*/" =
    .error ⟨⟨8,8⟩, "Malformed comment."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests.quotedOpener

/-- The star consumed by the nested opener cannot also start a close. -/
public theorem overlap : parseBytes "/*/*/".toUTF8 =
    .error ⟨⟨5,5⟩, "Malformed comment."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.BlockComment.Tests.overlap

end Silmaril.Wasm.Wax.Full.Parse.BlockComment.Tests
