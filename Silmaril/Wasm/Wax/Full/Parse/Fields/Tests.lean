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

/-- A nested string with both raw UTF-8 and binary data, followed by a character.
The eight payload bytes come from nineteen source bytes including the quotes. -/
public theorem literals :
    parseString "#[if(A)]{#![S=\"π\\n\\xFF\\u{1F600}\"]}#![C='λ']" = .ok
    [⟨.conditional (.var ⟨"A",⟨5,6⟩⟩)
      ⟨[⟨.moduleAnnotation [⟨"S",some (.ofDesc (.string none [207,128,10,255,240,159,152,128])
          ⟨14,33⟩),none,⟨9,34⟩⟩],⟨9,34⟩⟩],⟨0,35⟩⟩ none,⟨0,35⟩⟩,
     ⟨.moduleAnnotation [⟨"C",some (.ofDesc (.char 'λ') ⟨40,44⟩),none,⟨35,45⟩⟩],⟨35,45⟩⟩] :=
  Proofs.Wasm.Wax.Full.Parse.Fields.Tests.literals

/-- Hex escapes in characters stop at the ASCII boundary. -/
public theorem charHex : parseBytes "#![C='\\x7f']".toUTF8 = .ok
    [⟨.moduleAnnotation [⟨"C",some (.ofDesc (.char '\x7f') ⟨5,11⟩),none,⟨0,12⟩⟩],⟨0,12⟩⟩] :=
  Proofs.Wasm.Wax.Full.Parse.Fields.Tests.charHex

end Silmaril.Wasm.Wax.Full.Parse.Fields.Tests
