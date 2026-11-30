module

public import Silmaril.ProofFormats.ProblemRepresentation.Dasl.Defs
public import Silmaril.ProofFormats.DaslSyntax.Thms

public section

namespace Silmaril.ProofFormats.ProblemRepresentation.Dasl

open Silmaril.Formats (PER)
open Silmaril.Logic.Smt (SE readForms)
open Silmaril.Logic.Smt.Lra.Script (decodeForms?)

theorem decodeSmt_render (slots : DaslSyntax.InlinePrefix) (policy : DaslSyntax.Placement)
    (forms : List SE) :
    decodeSmt? (DaslSyntax.render slots policy (.list forms)) = decodeForms? forms := by
  simp [decodeSmt?, DaslSyntax.read_render]

/-- Once the text reader produces the forms, its typed result agrees with
that of a DASL rendering of the forms for every placement. -/
theorem decodeSmt_text (slots : DaslSyntax.InlinePrefix) (policy : DaslSyntax.Placement)
    {text : String} {forms : List SE} (h : readForms text.toUTF8.data.toList = some forms) :
    decodeSmt? (DaslSyntax.render slots policy (.list forms)) = Smt.parse? text := by
  change _ = (readForms text.toUTF8.data.toList).bind decodeForms?
  rw [decodeSmt_render, h, Option.bind_some]

/-- Applies in particular to the repository's signature-relative FOL grammar.
Changing the placement of a well-formed rendered item preserves its decoding. -/
theorem syntax_per {Item : Type} (grammar : DaslSyntax.Syntax Item) (item : Item)
    (first second : DaslSyntax.Placement) :
    (PER.ofDecoder grammar.recover).rel (grammar.write first item) (grammar.write second item) :=
  ⟨item, grammar.recover_write first item, grammar.recover_write second item⟩

end Silmaril.ProofFormats.ProblemRepresentation.Dasl
