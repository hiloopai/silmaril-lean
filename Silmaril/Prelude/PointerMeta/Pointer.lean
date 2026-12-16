module

public import Silmaril.Prelude.PointerMeta.Defs
public import Silmaril.Prelude.Pointer.Defs

/-! # Direct pointer declarations, independent of the referent -/

@[expose] public section
namespace Silmaril.PointerMeta

/-- Both typed and untyped runtime pointers supply PointerDecl. Purely
symbolic declarations require neither an address word nor a known target. -/
instance (priority := high) (T : Type) [PointerDecl T] : HasPointerInfo T := ⟨.direct⟩

end Silmaril.PointerMeta
