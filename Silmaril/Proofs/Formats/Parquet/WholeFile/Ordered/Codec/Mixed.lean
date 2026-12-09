module

public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed.Defs
import all Init.Data.Array.Basic
public import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Defs
import Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Reader.Thms
import Silmaril.Formats.Parquet.Footer.Validation.ListNames.Thms
import all Silmaril.Formats.Compression.Deflate.Decompress
import all Silmaril.Formats.Compression.Snappy.Defs
import all Silmaril.Formats.Parquet.FlatColumn.Defs
import all Silmaril.Formats.Parquet.FlatPage.Defs
import all Silmaril.Formats.Parquet.FlatScan.Defs
import all Silmaril.Formats.Parquet.FlatScan.Scalar.Defs
import all Silmaril.Formats.Parquet.FlatScan.Snappy.Defs
import all Silmaril.Formats.Parquet.Footer.Defs
import all Silmaril.Formats.Parquet.Footer.Framing.Defs
import all Silmaril.Formats.Parquet.Footer.Metadata.Defs
import all Silmaril.Formats.Parquet.Footer.Validation.Defs
import all Silmaril.Formats.Parquet.Hybrid.Defs
import all Silmaril.Formats.Parquet.Int32ByteArrayGroup.Defs
import all Silmaril.Formats.Parquet.Page.Checksum.Defs
import all Silmaril.Formats.Parquet.Page.Checksum.Scan.Defs
import all Silmaril.Formats.Parquet.Page.Defs
import all Silmaril.Formats.Parquet.Page.Header.Defs
import all Silmaril.Formats.Parquet.Payload.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.Defs
import all Silmaril.Formats.Parquet.Plain.ByteArray.File.Defs
import all Silmaril.Formats.Parquet.Plain.Defs
import all Silmaril.Formats.Parquet.ScalarPage.Defs
import all Silmaril.Formats.Parquet.Snapshot.Defs
import all Silmaril.Formats.ThriftCompact.Defs
import all Silmaril.Formats.ThriftCompact.Traversal.Defs
import all Silmaril.Prelude.Bytes.Digits.Defs

/-! Kernel-checked read of `mixed-codecs-v1.parquet` under the per-chunk codec relation.

Unfolding and the rewrite of the footer check's sibling-name `HashSet` to the
universally equal `Footer.ListNames` reference happen with the source
abstracted. Only `decide +kernel` sees the concrete bytes. It runs the
unmodified codec reader, including raw Snappy decompression of three leaves'
chunks, and the result goes through `readFile_valid`.

`import all Init.Data.Array.Basic` exposes the body of `Array.appendList`,
which Snappy literal expansion uses; without it kernel reduction is stuck. The
other `import all`s expose the Parquet, Thrift and Snappy bodies the reduction
unfolds. -/

public section

namespace Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Mixed

open Silmaril.Relational
open Silmaril.Formats.Parquet
open Silmaril.Formats.Parquet.WholeFile
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec
open Silmaril.Formats.Parquet.WholeFile.Ordered.Codec.Mixed
open Silmaril.Formats.Parquet.WholeFile.Ordered.Four (Cell normalized)

private def readsAs (source : Silmaril.Formats.Bytes)
    (expected : List (String × Kind) × List (List (Option Cell))) : Bool :=
  match readFile {} source with
  | .ok table => decide (normalized table = expected)
  | .error _ => false

private theorem valid_of_readsAs {source : Silmaril.Formats.Bytes}
    {expected : List (String × Kind) × List (List (Option Cell))}
    (check : readsAs source expected = true) :
    ∃ table, Ordered.Codec.valid source table ∧ normalized table = expected := by
  unfold readsAs at check
  split at check
  · rename_i table read
    exact ⟨table, readFile_valid read, of_decide_eq_true check⟩
  · exact absurd check Bool.false_ne_true

private theorem readsAs_of_eq : ∀ file, file = bytes → readsAs file expected = true := by
  intro file same
  unfold readsAs readFile Ordered.openFile Snapshot.check Footer.validate Footer.schemaLeaves
  rw [Footer.ListNames.schemaLeavesWith_eq]
  subst same
  decide +kernel

theorem valid_expected : ∃ table, Ordered.Codec.valid bytes table ∧ normalized table = expected :=
  valid_of_readsAs (readsAs_of_eq bytes rfl)

end Silmaril.Proofs.Formats.Parquet.WholeFile.Ordered.Codec.Mixed
