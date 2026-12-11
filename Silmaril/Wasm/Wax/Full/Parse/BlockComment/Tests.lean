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

end Silmaril.Wasm.Wax.Full.Parse.BlockComment.Tests
