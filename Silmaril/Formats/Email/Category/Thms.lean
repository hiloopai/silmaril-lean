module

public import Silmaril.Formats.Email.Category.Defs

@[expose] public section

namespace Silmaril.Formats.Email.Category

open Silmaril.Formats.Email

theorem Parser.rawPairToStructured_commutes {source : ByteArray} {object : Object}
    (h : Parser.parsedRaw.parse source = some object) :
    Parser.parsedStructured.parse source =
      some (Parser.rawPairToStructured.map source object) :=
  Parser.rawPairToStructured.preserves source object h

theorem Parser.structuredToCore_commutes {source : ByteArray} {object : Object}
    (h : Parser.parsedStructured.parse source = some object) :
    Parser.parsedCore.parse source =
      some (Parser.structuredToCore.map source object) :=
  Parser.structuredToCore.preserves source object h

theorem Parser.rawPairToRaw_commutes {source : ByteArray} {object : Object}
    (h : Parser.parsedRaw.parse source = some object) :
    Parser.raw.parse source = some (Parser.rawPairToRaw.map source object) :=
  Parser.rawPairToRaw.preserves source object h

theorem Parser.structuredToCore_comp_rawPairToStructured :
    Parser.rawPairToStructured ≫ Parser.structuredToCore =
      { map := fun source object =>
          Parser.structuredToCore.map source (Parser.rawPairToStructured.map source object)
        preserves := fun source object h =>
          Parser.structuredToCore.preserves source _
            (Parser.rawPairToStructured.preserves source object h)
        profile := le_trans Parser.rawPairToStructured.profile Parser.structuredToCore.profile } := by
  apply Parser.Hom.ext
  rfl

theorem Parser.rawPairToStructured_profile :
    Parser.parsedRaw.profile ≤ Parser.parsedStructured.profile :=
  Parser.rawPairToStructured.profile

theorem Parser.rawPairToCore_profile :
    Parser.parsedRaw.profile ≤ Parser.parsedCore.profile := by decide

end Silmaril.Formats.Email.Category
