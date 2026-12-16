module

public import Silmaril.Formats.Sqlite.TableLeaf.Defs
public import Silmaril.Formats.Sqlite.Record.Wire.Defs

/-! A compact leaf cell keeps its payload but loses the spelling of the cell varints. -/

@[expose] public section
namespace Silmaril.Formats.Sqlite.TableLeaf.Cell

/-- Select only the stored record bytes. The key and physical extent remain accessible. -/
structure PayloadView where
  cell : Cell

def payloadView (c : Cell) : PayloadView := ⟨c⟩

def PayloadView.contents (v : PayloadView) : ByteArray := v.cell.payload.data

instance : Blob.Image PayloadView := Blob.imageOfBytes PayloadView.contents
instance : Blob.Bytes PayloadView := Blob.Bytes.ofFn PayloadView.contents
instance : Blob.DynSized PayloadView := Blob.DynSized.ofBytes

/-- Leaf framing alone does not validate the record. -/
def record? (c : Cell) : Option Record.Wire.RecordSnapshot :=
  Snapshot.readFrom? Record.Wire.record? c.payloadView

end Silmaril.Formats.Sqlite.TableLeaf.Cell
