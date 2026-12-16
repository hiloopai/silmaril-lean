module

public import Silmaril.Prelude.CUnion.Tags
public import Silmaril.Prelude.ValueFamily.Defs

/-! # Explicit code assignment for a stored C discriminator -/

@[expose] public section
namespace Silmaril.ValueFamily

/-- A checked code table in family order. It supplies no byte reader. -/
class StoredTags {Fam : Type _} (F : Fam) [Family.{_,0,0} F] [Ordered F] (Code : Type) where
  tags : Silmaril.CUnion.Tags Code (Ordered.count F)

end Silmaril.ValueFamily
