module

public import Silmaril.Logic.Lem.Library.Structural.Source.Defs
import Silmaril.Proofs.Logic.Lem.Library.Structural.Source.Shape

/-! # Kernel replay of finite layouts in a nominal source link -/

public section
namespace Silmaril.Logic.Lem.Library.Structural.Source

/-- Inspecting each member, tag and position reflects equality of entire groups. -/
theorem shape_injective {H : Datatype.Header} : Function.Injective (shape (H := H)) :=
  Proofs.shape_injective

/-- Decide the same schema equality without reducing dependent casts
by extensional equality of finite field-indexing functions. -/
@[expose] def layoutEq (a b : Datatype.Adapter.Schema) : Decidable (a = b) :=
  if h : a.header = b.header then
    if g : shape (h ▸ a.group : Datatype.Group b.header) = shape b.group then
      .isTrue (by cases a; cases b; cases h; exact congrArg (Datatype.Adapter.Schema.mk _) (shape_injective g))
    else .isFalse fun eq => by subst b; exact g rfl
  else .isFalse fun eq => h (congrArg _ eq)

end Silmaril.Logic.Lem.Library.Structural.Source
