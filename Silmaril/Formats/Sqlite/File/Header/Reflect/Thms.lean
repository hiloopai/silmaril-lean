module

public import Silmaril.Formats.Sqlite.File.Header.Reflect.Defs
public import Silmaril.Prelude.CReflect.Projection

/-! Agreement with all 23 SQLite wire slots, independently of validation. -/

public section
namespace Silmaril.Formats.Sqlite.File.Header.Raw

open ScalarABI (Target)

theorem geometry (abi : Target) :
    (layoutIn abi Raw).toPair = (100, 1) := by cases abi <;> rfl

theorem Validated.geometry (abi : Target) :
    layoutIn abi Validated = layoutIn abi Raw := rfl

theorem Field.placement (abi : Target) :
    (group abi).placement = record.layout abi := by
  simp only [CReflect.Group.placement, LayoutTree.resolve_layout, CLayout.Record.layout, record]

theorem Field.member (abi : Target) (f : Field) :
    ((record.layout abi).row f.position).span = f.span := by
  cases abi <;> cases f <;> rfl

theorem projection (abi : Target) (f : Field) :
    let p := (CReflect.bindingIn abi Raw).field (0 : Fin 1) f
    Span.mk p.offset p.node.layout.size = f.span := by cases abi <;> cases f <;> rfl

theorem Validated.projection (abi : Target) (f : Field) :
    let p := (CReflect.bindingIn abi Validated).field (0 : Fin 1) f
    Span.mk p.offset p.node.layout.size = f.span := Raw.projection abi f

end Silmaril.Formats.Sqlite.File.Header.Raw
