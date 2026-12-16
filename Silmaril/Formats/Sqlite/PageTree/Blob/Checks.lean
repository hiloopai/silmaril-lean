module

import Silmaril.Formats.Sqlite.PageTree.Blob.Thms
import Silmaril.Formats.Sqlite.TableLeaf.Blob.Thms
import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Blob.Thms
import Silmaril.Prelude.Blob.Length.Defs
meta import Silmaril.Formats.Sqlite.PageTree.Blob.Defs
meta import Silmaril.Formats.Sqlite.TableLeaf.Blob.Defs
meta import Silmaril.Formats.Sqlite.BTree.Rowid.Write.Blob.Defs
meta import Silmaril.Prelude.Sector.ChunkPage.Defs

/-! Write one leaf, select its physical page and read its stored and projected rows. -/

namespace Silmaril.Formats.Sqlite

open BTree.Rowid

example (c : TableLeaf.Cell) : Blob.CoeAgreesAt c.payloadView := inferInstance
example (v : PageTree.StoreView) : (v : KnownBlob).size = v.length := rfl
example (p : Write.Page) (n : Nat) : Blob.ValEq p { p with number := n } :=
  (Write.Page.valEq_iff _ _).2 rfl

private def sample (key : Int64) : TableLeaf.Cell :=
  ⟨key, .ofList [3, 0, 9], 0, 5⟩

example : Blob.ValEq (sample 1).payloadView (sample 2).payloadView ∧
    TableLeaf.row? (sample 1) ≠ TableLeaf.row? (sample 2) :=
  ⟨(Blob.valEq_iff_bytes_eq _ _).2 rfl, by decide +kernel⟩

example (c : TableLeaf.Cell) (amount : Int64)
    (h : Sources.Reads (Record.Row.values? .utf8) c.payloadView [.null, .integer amount]) :
    TableLeaf.row? c = some (c.key.toInt, [.integer c.key, .integer amount]) :=
  (TableLeaf.row?_iff _ _).2 ⟨amount, h, rfl⟩

example : True := by
  fail_if_success have : Blob.Image TableLeaf.Cell := inferInstance
  fail_if_success have : Blob.Sized Write.Page := inferInstance
  fail_if_success have : Blob.Sized PageTree.StoreView := inferInstance
  fail_if_success have : SQLite.Image TableLeaf.Cell.PayloadView := inferInstance
  trivial

private meta def cfg : PageTree.Config := ⟨0, by decide, 0, by decide⟩
private meta def roundtrip : Option Bool := do
  let payload := Bytes.ofList [3, 0, 1, 42]
  let cells := [(Write.Cell.mk (-1) payload).bytes 512 none]
  let p ← (Write.layoutLeafBytes 512 2 [] cells).toOption
  let store := PageTree.Store.ofList (List.replicate 512 0 ++ p.bytes)
  let i : PageTree.Image := ⟨cfg, store, 2⟩
  let v ← File.Image.fullView? i p.number
  let [c] ← TableLeaf.read? (.ofByteArray (Blob.bytes v)) 0 | none
  let s ← c.record?
  return Blob.byteLength v == 512 && Blob.bytes v == Blob.bytes p &&
    s.data == payload.data && c.key == -1 &&
    decide (s.value.values? .utf8 = some #[.null, .integer 42]) &&
    decide (TableLeaf.row? c = some (-1, [.integer (-1), .integer 42]))

#guard roundtrip == some true

-- Page 2 from SQLite 3.46.1. The rowids use nine and two bytes respectively.
private meta def sqliteLeaf : List UInt8 :=
  [13, 0, 0, 0, 2, 1, 235, 0, 1, 242, 1, 235] ++ List.replicate 479 0 ++
  [4, 129, 0, 3, 0, 1, 42, 4] ++ List.replicate 9 255 ++ [3, 0, 1, 42]

#guard (TableLeaf.read? (Write.Page.mk 2 sqliteLeaf).view 0).any fun cs =>
  cs.map (·.key) == [-1, 128] && cs.all fun c =>
    Blob.bytes c.payloadView == ⟨#[3, 0, 1, 42]⟩ &&
    decide (TableLeaf.row? c = some (c.key.toInt, [.integer c.key, .integer 42]))

-- The fourth byte is physical padding. Framing can also succeed on an invalid record.
private meta def cell (bs : List UInt8) := TableLeaf.cell? (.ofBytes (.ofList bs)) 0
#guard (cell [1, 7, 1, 255]).any fun c =>
  c.stop == 4 && Blob.bytes c.payloadView == ⟨#[1]⟩ && c.record?.isSome && (TableLeaf.row? c).isNone
#guard (cell [1, 7, 1]).isNone
#guard (cell [2, 7, 2, 10]).any fun c => c.record?.isNone
#guard (cell [5, 7, 128, 4, 0, 1, 42]).any fun c =>
  c.record?.any fun s => s.data == ⟨#[128, 4, 0, 1, 42]⟩

-- One visible page, one hidden page and a partial trailing page.
private meta def tree : PageTree.Image :=
  ⟨{ cfg with reserved := 1, reserved_le := by decide },
   .ofList (List.replicate 511 0 ++ [17] ++ List.replicate 512 23 ++ [29]), 1⟩

#guard Blob.byteLength tree == 1025 && (Blob.bytes tree)[1024]? == some 29
#guard (File.Image.fullView? tree 1).any fun v => (Blob.bytes v)[511]? == some 17
#guard (File.Image.usableView? tree 1).any fun v => Blob.byteLength v == 511 && (Blob.bytes v)[511]? == none
#guard (File.Image.fullView? tree 0).isNone && (File.Image.fullView? tree 2).isNone
#guard (File.Image.usableView? {tree with logicalPageCount := 3} 3).isNone
#guard ((PageTree.StoreView.ofStore tree.store).sub? 511 2).any fun v =>
  Blob.bytes v == ⟨#[17, 23]⟩ && (v.sub? 2 0).isSome && (v.sub? 2 1).isNone

private meta def page := PageTree.StoragePageView.ofPage (ChunkPage.zero.setByte 4095 41)
#guard (page.sub? 4095 1).any fun v => Blob.bytes v == ⟨#[41]⟩ && (v.sub? 0 2).isNone

end Silmaril.Formats.Sqlite
