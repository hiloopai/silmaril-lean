module
import Silmaril.Formats.Lemon.Table.Construction.Actions.Defs

namespace Silmaril.Formats.Lemon.Table.Construction.Actions

-- An error keeps its position while the remaining reductions still compare.
example :
    resolve (some ⟨2, .nonassoc⟩) 3
      [.shift 7, .reduce ⟨12⟩ (some ⟨2, .nonassoc⟩), .reduce ⟨13⟩ (some ⟨3, .left⟩)] =
      [.error, .reduce ⟨13⟩] := by rfl

-- Equal reduce precedence preserves the earlier source occurrence.
example :
    resolve none 2 [.reduce ⟨2⟩ (some ⟨1, .left⟩), .reduce ⟨9⟩ (some ⟨1, .right⟩)] =
      [.reduce ⟨2⟩] := by rfl

end Silmaril.Formats.Lemon.Table.Construction.Actions
