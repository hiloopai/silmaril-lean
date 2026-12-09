module

public import Silmaril.Formats.Parquet.FlatColumn.Window.Selective.Defs
public import Silmaril.Formats.Parquet.Plain.ByteArray.Utf8.Defs

/-! Strict UTF-8 selected columns over the flat selective page plan. -/

public section

namespace Silmaril.Formats.Parquet.Plain.ByteArray.Utf8.Window

inductive PageError where
  | physical (cause : File.PageError)
  /-- Page-local value slot. The flat reader supplies the original page ordinal and offset. -/
  | invalidText (slot : Nat)
  deriving DecidableEq, Repr

/-- Reuse the original physical decoder and strict UTF-8 slot decoder on
each exact body. Preparation checks even the pages that a later query omits. -/
def decodePage (limits : File.Limits) (layout : FlatColumn.Layout) :
    FlatColumn.DecodePage String PageError := fun leaf metadata header body => do
  let raw ← (File.decodePage limits layout leaf metadata header body).mapError .physical
  decodeSlotsWith PageError.invalidText raw

/-- The annotated binding, original row group and physical reader limits are
fixed by the type of the returned immutable selective plan. -/
def prepare {name : String} {layout : FlatColumn.Layout} (checked : Utf8.Checked name layout)
    (limits : File.Limits) (group : Nat) :
    Except (FlatColumn.Window.Selective.Error PageError)
      (FlatColumn.Window.Selective.Prepared checked.physical.binding limits.column
        File.policy (decodePage limits layout) group) :=
  FlatColumn.Window.Selective.prepare checked.physical.binding limits.column File.policy
    (decodePage limits layout) group

end Silmaril.Formats.Parquet.Plain.ByteArray.Utf8.Window
