module

public import Silmaril.Wasm.Wax.Full.Parse.Fields.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Parse.Fields.Tests

/-! Closed applications of the field grammar. Computation checks only the local
lexical obligations. The leading comment uses four scalars but five bytes. -/

namespace Silmaril.Wasm.Wax.Full.Parse.Fields.Tests

public theorem mixed : parseString "//π\n#[if(A)]{type X=Y;};#[else]{#![Z]}" = .ok
    [⟨.conditional (.var ⟨"A",⟨10,11⟩⟩)
      ⟨[⟨.typeAlias ⟨"X",⟨19,20⟩⟩ (.alias ⟨"Y",⟨21,22⟩⟩),⟨14,23⟩⟩],⟨5,24⟩⟩
      (some ⟨[⟨.moduleAnnotation [{name := "Z", value := none, guard := none, span := ⟨33,38⟩}],
        ⟨33,38⟩⟩],⟨25,39⟩⟩),⟨5,39⟩⟩] :=
  Proofs.Wasm.Wax.Full.Parse.Fields.Tests.mixed

public theorem stray : parseBytes ";};".toUTF8 =
    .error ⟨⟨1,2⟩, "Expecting a module field or the end of the file."⟩ :=
  Proofs.Wasm.Wax.Full.Parse.Fields.Tests.stray

end Silmaril.Wasm.Wax.Full.Parse.Fields.Tests
