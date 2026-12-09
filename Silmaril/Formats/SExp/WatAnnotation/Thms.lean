module

public import Silmaril.Formats.SExp.WatAnnotation.Defs
import Silmaril.Proofs.Formats.SExp.WatAnnotation

public section

/-! # The checked WAT lexer keeps every earlier result

Accepting annotation payloads with nested groups and nested annotations changed no
result the lexer gave before: on every input the frozen frontend (`Defs`) accepted, the
current one returns the same tokens, and the same S-expression. The grammar
(`EncodingWatDefs`) is unchanged, and so is the meaning of an annotation: whitespace.
Proofs in `Silmaril/Proofs/Formats/SExp/WatAnnotation.lean`. -/

namespace Silmaril.Formats.SExpEncoding.Wat

/-- Annotations: every earlier success is kept, with the same spelling and remainder. -/
theorem annotationTail?_of_v0 (cs : Chars) (t : AnnotationTail cs)
    (h : annotationTailV0? cs = some t) : annotationTail? cs = some t :=
  Silmaril.Proofs.Formats.SExp.WatAnnotation.annotationTail?_of_v0 cs t h

/-- Token lexing: every earlier success is kept, with the same tokens. -/
theorem lexGoFull_of_v0 (p : Profile) (n : Nat) (cs : Chars) (ts : List Tok)
    (h : lexGoFullV0 p n cs = some ts) : lexGoFull p n cs = some ts :=
  Silmaril.Proofs.Formats.SExp.WatAnnotation.lexGoFull_of_v0 p n cs ts h

/-- The whole checked lexer: every earlier reading is kept. -/
theorem sexpWatFullExec?_of_v0 {p : Profile} {s : String} {t : SExp}
    (h : sexpWatFullExecV0? p s = some t) : sexpWatFullExec? p s = some t :=
  Silmaril.Proofs.Formats.SExp.WatAnnotation.sexpWatFullExec?_of_v0 h

end Silmaril.Formats.SExpEncoding.Wat
