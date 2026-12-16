module

public import Silmaril.Formats.Sqlite.Wal.Header.Reflect.Defs
public import Silmaril.Prelude.PointerMeta.Full

@[expose] public section
namespace Silmaril.Formats.Sqlite.Wal.Header

instance : PointerMeta.Children Checked where
  child _ _ := inferInstanceAs (HasPointerInfo UInt32)
  policy := .payloads

theorem Checked.pointerFree : PointerFree Checked := by decide +kernel

end Silmaril.Formats.Sqlite.Wal.Header
