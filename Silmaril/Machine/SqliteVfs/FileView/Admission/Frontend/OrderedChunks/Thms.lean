module

public import Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.Defs
public import Silmaril.Machine.SqliteVfs.FileView.Admission.VdbeLeaf.Defs
public import Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews.Defs
import Silmaril.Proofs.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.Leaf

@[expose] public section

namespace Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks

open Silmaril.Formats.Sqlite
open Silmaril.Machine.SqliteVfs
open Silmaril.Machine.SqliteVfs.ReadSplit.Fragments (readFragments fragmentRequests)
open Silmaril.Machine.SqliteVfs.ReadSplit.Fragments.ReferenceSnapshot.AgreeingViews (ReadsAgreeingViews)
open _root_.Silmaril.Machine.SqliteVfs.FileView.Admission.VdbeLeaf (btreeHeaderOffset)

/-- Two ordered reads of one handler supply a page of a parsed image in two
positive chunks. The first call starts from `start` at the page offset. The
second starts from the state the first call actually returned, at the next
offset. Each call satisfies the read contract on its current view. That view
agrees with a chunk-local reference, and the reference agrees with the image
source only on that chunk's interval.

The conclusion separates three facts. Admission: both requests lie inside the
selected signed bounds. Presence: each call returns a full `.ok` reply, never a
zero-padded short read. Content: the merged reply is exactly the page, and the
restricted frontend gives the same result on it as on the parsed page view at
the page's b-tree header offset, for every SQL string. The handler and its
views are a logical model. The statement makes no claim about native SQLite. -/
theorem ordered_chunk_reads_leaf_query {State : Type} (handler : Handler State)
    (view : State → Bytes) (handle : Handle) (start : State)
    {source : Silmaril.Formats.Bytes} {image : File.Image} {number : Nat} {page : File.View}
    (parsed : File.parse? source = some image) (found : image.page? number = some page)
    (left right : Bytes) (first second : Nat) (split : first + second = image.header.pageSize)
    (leftAgrees : ∀ i, i < first →
      image.source.toList[(number - 1) * image.header.pageSize + i]? =
        left[(number - 1) * image.header.pageSize + i]?)
    (rightAgrees : ∀ i, i < second →
      image.source.toList[(number - 1) * image.header.pageSize + first + i]? =
        right[(number - 1) * image.header.pageSize + first + i]?)
    (leftRead : ReadsAgreeingViews handler view left handle start
      ((number - 1) * image.header.pageSize) [first])
    (rightRead : ReadsAgreeingViews handler view right handle
      (handler start (.read handle ((number - 1) * image.header.pageSize : Nat) first)).2
      ((number - 1) * image.header.pageSize + first) [second]) :
    let offset := (number - 1) * image.header.pageSize
    let firstCall := handler start (.read handle offset first)
    let secondCall := handler firstCall.2 (.read handle (offset + first : Nat) second)
    let result := readFragments handler handle start offset first [second]
    let base := btreeHeaderOffset number
    (0 < first ∧ 0 < second ∧ ReadRange offset first ∧ ReadRange (offset + first : Nat) second) ∧
      result.file = secondCall.2 ∧
      Trace.Valid handler start result.trace result.file ∧
      result.trace.map Exchange.request = fragmentRequests handle offset [first, second] ∧
      ∃ head tail, firstCall.1 = .ok head ∧ secondCall.1 = .ok tail ∧
        result.reply = some (.ok (head ++ tail)) ∧
        (head ++ tail).length = image.header.pageSize ∧
        (∀ i, i < image.header.pageSize → (head ++ tail)[i]? = page.get? i) ∧
        ∀ sql, Frontend.query (File.View.ofBytes (Silmaril.Formats.Bytes.ofList (head ++ tail))) base sql =
          Frontend.query page base sql :=
  Proofs.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks.ordered_chunk_reads_leaf_query
    handler view handle start parsed found left right first second split leftAgrees rightAgrees
    leftRead rightRead

end Silmaril.Machine.SqliteVfs.FileView.Admission.Frontend.OrderedChunks
