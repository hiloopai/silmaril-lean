module

public import Silmaril.Formats.JsonSchema.Load.Defs
public import Silmaril.Formats.JsonSchema.Thms
import Silmaril.Proofs.Formats.JsonSchema.Load

/-!
# Loaded documents and entrypoints

* `loadWith_closed`, `loadJson_closed`: every reference of a loaded document resolves (`Document.closed`), so an
  `undecided` outcome comes only from fuel or from the regex oracle.
* `validateJsonText_valid` and `validateJsonText_invalid`: a `valid` (`invalid`) report means the
  schema bytes load to a document and the instance bytes read to a JSON value that is `ValidA`
  (`InvalidA`) for it.
-/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.Load

open Silmaril.Formats Silmaril.Formats.JsonSchema

theorem loadWith_closed {o : Options} {base : String} {externals : List (String × Json)}
    {v : Json} {doc : Document} (h : loadWith o base externals v = .ok doc) :
    doc.closed = true :=
  Proofs.Formats.JsonSchema.Load.loadWith_closed h

theorem loadJson_closed {o : Options} {v : Json} {doc : Document} (h : loadJson o v = .ok doc) :
    doc.closed = true :=
  Proofs.Formats.JsonSchema.Load.loadJson_closed h

theorem validateJsonText_valid {o : Options} {regex : String → String → Option Bool} {fuel : Nat}
    {s i : Bytes} (h : validateJsonText o regex fuel s i = .outcome .valid) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧ Annotation.ValidA (Dialect.json regex) doc v :=
  Proofs.Formats.JsonSchema.Load.validateJsonText_valid h

theorem validateJsonText_invalid {o : Options} {regex : String → String → Option Bool}
    {fuel : Nat} {s i : Bytes} (h : validateJsonText o regex fuel s i = .outcome .invalid) :
    ∃ doc v, loadBytes o s = .ok doc ∧ readJson i = .ok v ∧
      Annotation.InvalidA (Dialect.json regex) doc v :=
  Proofs.Formats.JsonSchema.Load.validateJsonText_invalid h

end Silmaril.Formats.JsonSchema.Load
