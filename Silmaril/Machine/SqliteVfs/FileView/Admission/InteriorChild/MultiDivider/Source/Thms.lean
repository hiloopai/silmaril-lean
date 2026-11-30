module

public import Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Defs
import Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Source.Read

@[expose] public section

namespace Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider

open Silmaril.Formats.Sqlite

/-- The parser preserves pointer-array order including each cell offset,
child pointer and exact signed varint decode. The special rightmost
pointer is read from the table-interior header. -/
theorem decoded_pointer_sources (view : File.View) (base : Nat) (page : Interior)
    (parsed : Interior.read? view base = some page) :
    view.be? (base + 3) 2 = some page.dividers.length ∧
      view.be? (base + 8) 4 = some page.rightmost ∧
      ∀ index cell, page.dividers[index]? = some cell →
        view.be? (base + 12 + 2 * index) 2 = some cell.start ∧
        view.be? cell.start 4 = some cell.leftChild ∧
        ∃ bits : UInt64, Varint.read? view (cell.start + 4) = some (bits, cell.stop) ∧
          cell.upperKey = File.signed 8 bits.toNat :=
  Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider.Source.decoded_pointer_sources view base page parsed

end Silmaril.Machine.SqliteVfs.FileView.Admission.InteriorChild.MultiDivider
