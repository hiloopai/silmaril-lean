module

public import Silmaril.Formats.Sqlite.File.View.Defs

/-! # Operational page interface for SQLite file readers

A page representation supplies a coherent byte view.  This is deliberately a
small operational interface; kernel-friendly `KBytesPage`/`KTokens` and the
fixed 4096-byte `StoragePage` hierarchy remain the shared page-tree
abstractions and are not duplicated here.
-/

@[expose] public section
namespace Silmaril.Formats.Sqlite.File

universe u v

namespace Page

/-- A page representation `P` with associated observable byte view `V`.
`V` is an `outParam` so an instance fixes one coherent view backend for `P`. -/
class Ops (P : Type u) (V : outParam (Type v)) [View.Ops V] where
  /-- Storage page size in bytes.  Reserved bytes do not shrink this value. -/
  size : P → Nat
  /-- Full storage-page view. -/
  view : P → V

/-- Laws tying a page's operational view to its storage size. -/
class LawfulOps (P : Type u) (V : outParam (Type v)) [View.Ops V] [Ops P V] : Prop where
  view_extent (page : P) : View.extent (Ops.view page) = Ops.size page

/-- Full view of a page. -/
def view {P : Type u} {V : Type v} [View.Ops V] [Ops P V] (page : P) : V :=
  Ops.view page

/-- Storage size of a page. -/
def size {P : Type u} {V : Type v} [View.Ops V] [Ops P V] (page : P) : Nat :=
  Ops.size page

instance instOpsView : Ops View View where
  size := View.length
  view := id

instance instLawfulOpsView : LawfulOps View View where
  view_extent := by intro page; rfl

end Page

end Silmaril.Formats.Sqlite.File
